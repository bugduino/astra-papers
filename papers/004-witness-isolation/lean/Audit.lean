import Main
import Lean.Util.CollectAxioms

/-!
Check the dependency closure of every theorem in the listed study modules.
Fail the build for an admission, an extra axiom or a missing module.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`Binary, `Boost, `Chance, `Circuit, `Combine, `Detect, `Dots, `Draws, `Eliminate, `Encoded, `Endpoint, `FromUnique, `Hybrid, `IsolationList, `Main, `Margins, `Moments, `Observer, `Potential, `Question, `Region, `Resolve, `RowCost, `Sizes, `SolverCost, `Sources, `Syntax, `Tags, `Tape, `Unroll, `Vote]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Lean.CollectAxioms.State := {}
  let mut total := 0
  for mod in modules do
    let some idx := env.getModuleIdx? mod
      | throwError "Missing study module {mod}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      if let .axiomInfo _ := c then
        -- The compiler produces internal unsafe runtime stubs. A theorem
        -- depending on any such stub still fails the check below.
        unless c.isUnsafe && c.name.isInternal do
          throwError "Local axiom {c.name}"
      if c.isTheorem then
        checked := (((Lean.CollectAxioms.collect c.name).run env).run checked).2
        for a in checked.axioms do
          unless allowed.contains a do
            throwError "{c.name} depends on {a}"
        total := total + 1
  logInfo m!"Checked axiom dependencies of {total} theorem declarations in {modules.length} modules."
