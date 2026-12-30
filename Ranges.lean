import Lean

/- Read compiler-reported source positions for local declarations only. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  let target :: names := args | throw <| IO.userError "expected a module"
  enableInitializersExecution
  let env ← importModules #[{module := target.toName}] {} (loadExts := true)
  let mut result := #[]
  for mod in names do
    let some idx := env.getModuleIdx? mod.toName
      | throw <| IO.userError s!"missing {mod}"
    for n in env.header.moduleData[idx]!.constNames do
      let some r := (declRangeExt.find? (level := .exported) env n <|>
                     declRangeExt.find? (level := .server) env n) | continue
      let a := r.range.pos
      let b := r.range.endPos
      result := result.push <| Json.mkObj [
        ("module", toJson mod), ("name", toJson n.toString),
        ("span", toJson [a.line, a.column, b.line, b.column])]
  IO.println (Json.arr result).compress

