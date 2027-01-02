import Study025
import Lean

/-! Inspect the checked environment using the same dependency traversal
as #print axioms. The shared visited set allows us to check every safe
local declaration, including private proofs, in a single pass. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := ["Study025"]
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
#print axioms Study025.sameInputs
#print axioms Study025.graphDrop
#print axioms Study025.oneBatchLoss
#print axioms Study025.leafPayment
#print axioms Study025.balancedRatio
#print axioms Study025.powerRatio
#print axioms Study025.aggregate
#print axioms Study025.iterateWeight
#print axioms Study025.missBound
#print axioms Study025.decoderBound
#print axioms Study025.baseline
#print axioms Study025.halfBase
#print axioms Study025.weightCertificate
#print axioms Study025.batchCount
#print axioms Study025.smallPatterns
#print axioms Study025.ambientVolume
