import Study024
import Lean

/-! Inspect the checked environment using the same dependency traversal
as #print axioms. The shared visited set allows us to check every safe
local declaration, including private proofs, in a single pass. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := ["Study024"]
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
#print axioms Study024.project
#print axioms Study024.overlap
#print axioms Study024.sqrt_sum
#print axioms Study024.mixture
#print axioms Study024.clean
#print axioms Study024.swap_bound
#print axioms Study024.tilt
#print axioms Study024.contrast
#print axioms Study024.noise_exponent
#print axioms Study024.noisy
#print axioms Study024.row_slack
#print axioms Study024.row_bound
#print axioms Study024.cardinality_bound
#print axioms Study024.hamming_sum
#print axioms Study024.hamming_moment
#print axioms Study024.observed
#print axioms Study024.tv_mixture
