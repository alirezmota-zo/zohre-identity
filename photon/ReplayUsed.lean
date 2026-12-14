import Lean.CoreM
import Lean.Replay

/-!
Read the six compiled modules, take the transitive closure of the twenty-six reported
theorems, check the axiom whitelist and run Lean 4.35's replay on this closure
starting with an empty environment. This program is a driver for the same
Lean kernel, not an external verifier. It declares no mathematical theorem.
-/

open Lean

def roots : List Name :=
  [`Zohre.pointwise, `Zohre.strong_bounds, `Zohre.comparison, `Zohre.two_tests,
   `Zohre.field_equality, `Zohre.photon_identity, `Zohre.readings, `Zohre.Sharp.sharp_interval,
   `Zohre.Sharp.loss_eq_mean,
   `Zohre.Sharp.attained,
   `Zohre.Sharp.coeff_pos,
   `Zohre.Sharp.sharp_sum,
   `Zohre.Sharp.explicit_lower,
   `Zohre.Sharp.optimal,
   `Zohre.Sharp.log_bound,
   `Zohre.Sharp.height300,
   `Zohre.has_full_product,
   `Zohre.photon_full,
   `Zohre.photon_projected,
   `Zohre.Beta.mathlib_beta,
   `Zohre.Beta.identify,
   `Zohre.Beta.multiplicities,
   `Zohre.Beta.completed_zeros,
   `Zohre.Beta.specialize,
   `Zohre.Beta.heights,
   `Zohre.Beta.reduce]

def collect (env : Environment) : IO (Std.HashMap Name ConstantInfo) := do
  let mut pending := roots.toArray
  let mut found : Std.HashMap Name ConstantInfo := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if found.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing dependency {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"unsafe or partial dependency {n}"
    found := found.insert n ci
    for k in ci.getUsedConstantsAsSet do
      if !found.contains k then pending := pending.push k
    match ci with
    | .inductInfo i => pending := pending ++ i.all.toArray
    | .quotInfo _ => pending := pending.push `Eq
    | .axiomInfo a =>
        if ![`propext, `Classical.choice, `Quot.sound].contains a.name then
          throw <| IO.userError s!"unexpected axiom {a.name}"
        IO.println s!"Axiom dependency {a.name}"
    | _ => pure ()
  return found

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `ZohrePhoton}, {module := `SharpKernel},
      {module := `SharpDefect}, {module := `SharpConstants}, {module := `FullProduct}, {module := `BetaBridge}] {} fun env => do
    for n in roots do
      let some (.thmInfo _) := env.find? n | throw <| IO.userError s!"missing input theorem {n}"
    let deps ← collect env
    IO.println s!"Replaying {deps.size} declarations for {roots.length} theorems in a fresh environment."
    (← IO.getStdout).flush
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay deps
    -- Newly checked entries live in the kernel's second map. An elaborator-level
    -- query only inspects imported and asynchronously elaborated constants.
    for (n, _) in deps do
      if (checked.find? n).isNone then
        throw <| IO.userError s!"missing kernel declaration {n}"
    for n in roots do
      let some (.thmInfo t) := checked.find? n | throw <| IO.userError s!"missing output theorem {n}"
      if t.type != (env.find? n).get!.type then throw <| IO.userError s!"type mismatch at {n}"
      let some (.thmInfo orig) := env.find? n | throw <| IO.userError s!"missing input theorem {n}"
      if t.value != orig.value then throw <| IO.userError s!"proof mismatch at {n}"
      IO.println s!"Accepted {n}"
    IO.println "Dependency replay passed."

