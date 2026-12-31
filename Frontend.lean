import Lean

/-!
Run a trusted source file through its own compiler's command parser and elaborator.
The only output is a description of original source spans and local kernel additions.
-/

open Lean Elab

namespace Shaker.Frontend

private def checkErrors (messages : MessageLog) : IO Unit := do
  if messages.hasErrors then
    for msg in messages.toList do
      if msg.severity == .error then throw <| IO.userError (← msg.toString)
    throw <| IO.userError "Frontend rejected input"

/-- Lean normalizes CRLF before parsing. Map back to file bytes for edits. -/
private def offset (input : Parser.InputContext) (original : FileMap)
    (pos : String.Pos.Raw) : Nat :=
  if input.inputString.utf8ByteSize == original.source.utf8ByteSize then pos.byteIdx
  else (original.ofPosition (input.fileMap.toPosition pos)).byteIdx

private def span (input : Parser.InputContext) (original : FileMap)
    (syntaxNode : Syntax) : IO (Nat × Nat) := do
  let some range := syntaxNode.getRange?
    | throw <| IO.userError "No source range for parsed command"
  let a := offset input original range.start
  let b := offset input original range.stop
  unless a < b && b <= original.source.utf8ByteSize do
    throw <| IO.userError s!"Invalid command span {a}..{b}"
  return (a,b)

private def imports (input : Parser.InputContext) (original : FileMap)
    (header : HeaderSyntax) : IO (Array Json) := do
  let nodes := header.raw[2].getArgs
  let deps := header.imports (includeInit := false)
  unless nodes.size == deps.size do
    throw <| IO.userError "Unknown module header structure"
  let mut rows := #[]
  for node in nodes, dep in deps do
    let (a,b) ← span input original node
    rows := rows.push (Json.mkObj [
      ("module", toJson dep.module.toString),
      ("phase", toJson (if dep.isMeta then "meta" else "normal")),
      ("visibility", toJson (if dep.isExported then "public" else "private")),
      ("explicitPublic", toJson (dep.isExported && header.isModule)),
      ("all", toJson dep.importAll), ("start", toJson a), ("end", toJson b)])
  return rows

private def plainDecl (cmd : Syntax) : Bool := Id.run do
  unless cmd.isOfKind ``Parser.Command.declaration && cmd.getNumArgs == 2 do return false
  let modifiers := cmd[0]
  unless modifiers.isOfKind ``Parser.Command.declModifiers && modifiers.getNumArgs == 7 &&
      modifiers[1].isNone && modifiers[5].isNone && modifiers[6].isNone do return false
  unless [``Parser.Command.definition, ``Parser.Command.«abbrev», ``Parser.Command.«theorem»,
          ``Parser.Command.«opaque», ``Parser.Command.«inductive», ``Parser.Command.«structure»].contains
          cmd[1].getKind do return false
  for node in cmd.topDown do
    if node.isOfKind ``Parser.Command.classTk || node.isOfKind ``Parser.Term.«attributes» ||
        node.isOfKind ``Parser.Command.«meta» || node.isOfKind ``Parser.Command.derivingClass then
      return false
  return true

private def role (cmd : Syntax) (names : Array Name) : String := Id.run do
  if cmd.isOfKind ``Parser.Command.«open» && cmd[1].isOfKind ``Parser.Command.openSimple &&
      names.isEmpty then return "open"
  if names.isEmpty then return "keep"
  if plainDecl cmd then return "declaration"
  if cmd.isOfKind ``Parser.Command.«mutual» && !cmd[1].getArgs.isEmpty &&
      cmd[1].getArgs.all plainDecl then return "declaration"
  return "keep"

private abbrev LocalMap := PHashMap Name ConstantInfo

/-- Lean's staged constant map is append-only. Persist its local root after each
    command. One traversal of the final map and a binary search per name recover
    command ownership without scanning every local declaration on every step. -/
private def owners (snapshots : Array LocalMap) : IO (Array (Array Name)) := do
  let mut groups : Array (Array Name) := Array.replicate snapshots.size #[]
  let some last := snapshots.back? | return groups
  for (name, _) in last do
    let mut lo := 0
    let mut hi := snapshots.size
    while lo < hi do
      let mid := (lo + hi) / 2
      if snapshots[mid]!.contains name then hi := mid else lo := mid + 1
    if lo >= snapshots.size then throw <| IO.userError s!"No command owns {name}"
    groups := groups.modify lo (·.push name)
  return groups

private structure Step where
  cmd : Syntax
  start : Nat
  stop : Nat
  inMeta : Bool

private def describe (step : Step) (added : Array Name) : Json :=
  let names := added.qsort Name.lt
  let disposition := if step.inMeta then "keep" else role step.cmd names
  Json.mkObj [
    ("kind", toJson step.cmd.getKind.toString), ("role", toJson disposition),
    ("names", toJson (names.map Name.toString)),
    ("start", toJson step.start), ("end", toJson step.stop)]

private def scan (file : String) (target : Name) : IO Json := do
  let source ← IO.FS.readFile file
  let original := FileMap.ofString source
  let input := Parser.mkInputContext source file
  let (header, ps, messages) ← Parser.parseHeader input
  checkErrors messages
  let entries ← imports input original header
  let opts := Elab.async.set {} false
  let (env, logs) ← processHeader header opts messages input (mainModule := target)
  checkErrors logs
  let mut s : Lean.Elab.Frontend.State := {
    parserState := ps, cmdPos := ps.pos, commandState := Command.mkState env {} opts }
  let mut steps : Array Step := #[]
  let mut snapshots := #[]
  let mut prev := offset input original ps.pos
  repeat
    let scope := s.commandState.scopes.head!
    let pmctx : Parser.ParserModuleContext := {
      env := s.commandState.env, options := scope.opts,
      currNamespace := scope.currNamespace, openDecls := scope.openDecls}
    let (cmd, next, parseLog) := Parser.parseCommand input pmctx s.parserState {}
    checkErrors parseLog
    if next.recovering || cmd.hasMissing then throw <| IO.userError "Incomplete parser output"
    s := {s with parserState := next, cmdPos := s.parserState.pos}
    let (_, result) ← ((Lean.Elab.Frontend.elabCommandAtFrontend cmd).run
      {inputCtx := input}).run s
    s := result
    checkErrors s.commandState.messages
    if cmd.isOfKind ``Parser.Command.eoi then break
    if Parser.isTerminalCommand cmd then throw <| IO.userError "Unexpected terminal command"
    let (a,b) ← span input original cmd
    if a < prev then throw <| IO.userError "Overlapping command spans"
    prev := b
    snapshots := snapshots.push s.commandState.env.constants.map₂
    steps := steps.push ⟨cmd, a, b, scope.isMeta⟩
  for task in s.commandState.snapshotTasks do
    for snap in task.get.getAll do checkErrors snap.diagnostics.msgLog
  let rows := steps.zipWith describe (← owners snapshots)
  return Json.mkObj [
    ("lean", toJson Lean.versionString), ("module", toJson target.toString),
    ("headerEnd", toJson (offset input original ps.pos)), ("isModule", toJson (HeaderSyntax.isModule header)),
    ("imports", Json.arr entries), ("commands", Json.arr rows)]

end Shaker.Frontend

unsafe def main (args : List String) : IO Unit := do
  let [file, target] := args
    | throw <| IO.userError "Usage: lean --run Frontend.lean FILE MODULE"
  enableInitializersExecution
  let (_, report) ← IO.FS.withIsolatedStreams (Shaker.Frontend.scan file target.toName)
  IO.println report.compress

