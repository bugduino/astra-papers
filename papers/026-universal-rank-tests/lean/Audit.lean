import Study026
import Lean

/-! Inspect the checked environment using the same dependency traversal
as #print axioms. The shared visited set allows us to check every safe
local declaration, including private proofs, in a single pass. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := ["Study026"]
  let mut found : CollectAxioms.State := {}
  let mut count := 0
  for s in names do
    let some i := env.getModuleIdx? s.toName | throwError "Not imported: {s}"
    for ci in env.header.moduleData[i.toNat]!.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throwError "Local axiom {ci.name}"
      found := ((CollectAxioms.collect ci.name).run env).run found |>.2
      count := count + 1
  let allowed := #[`Classical.choice, `Quot.sound, `propext]
  for a in found.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  IO.println s!"Checked {count} safe declarations across {names.length} local modules."
  IO.println s!"Axioms used: {found.axioms.qsort Name.lt}"
#print axioms Study026.splitCost
#print axioms Study026.pairCost
#print axioms Study026.diagonalClip
#print axioms Study026.iterError
#print axioms Study026.errorStep
#print axioms Study026.summableError
#print axioms Study026.blocksChebyshev
#print axioms Study026.signCost
#print axioms Study026.successFraction
#print axioms Study026.scalarDensity
#print axioms Study026.clippedRank
#print axioms Study026.powerTail
#print axioms Study026.conditionalChoice
#print axioms Study026.unionSum
#print axioms Study026.unionExponent
#print axioms Study026.mixSchedule
#print axioms Study026.barrierGap
#print axioms Study026.copyBudget
#print axioms Study026.massTrace
#print axioms Study026.copyScale
#print axioms Study026.rounding
#print axioms Study026.weightedOverlap
#print axioms Study026.clippedTrace
