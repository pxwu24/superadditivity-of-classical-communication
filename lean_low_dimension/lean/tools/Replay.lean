import Lean.Replay
import Lean.Util.Path
import Lean.Environment

/-!
Optional second pass for the built project. This reads only the project
modules in one directory. It imports their external dependencies and replays
the local declarations through Lean's own kernel in a single batch.
Usage after lake build: lake env lean --run tools/Replay.lean
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let dir : System.FilePath := args.headD ".lake/build/lib/lean/FiveQubit"
  let mut localDecls : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  let mut count := 0
  let mut seen : NameSet := {}
  for ent in ← dir.readDir do
    if ent.path.extension == some "olean" then
      let parts ← readModuleDataParts #[ent.path]
      let some (m,_) := parts[0]? | throw <| IO.userError "empty object file"
      if m.isModule then throw <| IO.userError "expected plain non-module-system .olean"
      for im in m.imports do
        if !(`FiveQubit).isPrefixOf im.module && !(seen.contains im.module) then
          imports := imports.push im
          seen := seen.insert im.module
      for c in m.constants do
        if let .axiomInfo _ := c then throw <| IO.userError s!"unexpected axiom {c.name}"
        if let some old := localDecls[c.name]? then
          if old != c then throw <| IO.userError s!"conflicting duplicate {c.name}"
        localDecls := localDecls.insert c.name c
      count := count+1
  unless count == 111 do
    throw <| IO.userError s!"expected 111 local modules, found {count}"
  unless localDecls.contains `FiveQubit.FinalCertificate.stronger do
    throw <| IO.userError "missing the sector reduction"
  unless localDecls.contains `FiveQubit.Manuscript.main do
    throw <| IO.userError "missing the main theorem"
  IO.println s!"Read {count} local modules, {localDecls.size} declarations."
  let env ← importModules imports {} (trustLevel := 0)
  let checked ← env.toKernelEnv.replay localDecls
  unless (checked.find? `FiveQubit.Manuscript.main).isSome do
    throw <| IO.userError "main theorem missing after replay"
  IO.println "Kernel replay passed. Manuscript.main retains its explicit SDPBound premise."

