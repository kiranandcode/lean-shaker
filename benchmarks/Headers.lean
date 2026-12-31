import Lean

/- Parse headers only. Never elaborate the input files or run their initializers. -/
open Lean Elab

private def names (header : HeaderSyntax) :=
  (header.imports (includeInit := false)).map fun i => i.module.toString

def main (files : List String) : IO Unit := do
  for file in files do
    let input := Parser.mkInputContext (← IO.FS.readFile file) file
    let (header, _, log) ← Parser.parseHeader input
    if log.hasErrors then throw <| IO.userError s!"Cannot parse header of {file}"
    IO.println (Json.mkObj [("file", toJson file), ("imports", toJson (names header))]).compress
