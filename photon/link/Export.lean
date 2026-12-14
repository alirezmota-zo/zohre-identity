import LeanExport.Basic
open Lean LeanExport
/-!
Emit the local declarations needed by the specialization, skipping those
already in the pinned proof. Every use is checked against the actual
external declaration by the checker of the concatenated stream.
-/
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let lines ← IO.FS.lines "build/common.txt"
  let common : Std.HashSet String := Std.HashSet.ofArray lines
  let env ← importModules #[{module := `BetaBridge}] {}
  let mut seen : NameHashSet := {}
  for (n,_) in env.constants do
    if common.contains (n.toString false) then seen := seen.insert n
  IO.eprintln s!"Shared declarations skipped at export: {seen.size}"
  let skip := seen
  LeanExport.M.run env do
    initState env []
    modify fun st => {st with visitedConstants := skip}
    dumpMetadata
    dumpConstant `Zohre.Beta.reduce
