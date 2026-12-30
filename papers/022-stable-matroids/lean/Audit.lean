import Study022
import Lean

/-! Inspect the checked environment using the same dependency traversal
as #print axioms. The shared visited set allows us to check every safe
local declaration, including private proofs, in a single pass. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := ["Study022"]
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
#print axioms Study022.clipped
#print axioms Study022.hit
#print axioms Study022.rayLog
#print axioms Study022.rayBound
#print axioms Study022.noneCost
#print axioms Study022.oneCost
#print axioms Study022.meanMode
#print axioms Study022.uniqueCenter
#print axioms Study022.twoCaps
#print axioms Study022.newElt
#print axioms Study022.capExchange
