import Study023
import Lean

/-! Inspect the checked environment using the same dependency traversal
as #print axioms. The shared visited set allows us to check every safe
local declaration, including private proofs, in a single pass. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := ["Study023"]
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
#print axioms Study023.isometry
#print axioms Study023.partition_energy
#print axioms Study023.advice
#print axioms Study023.contraction_budget
#print axioms Study023.moment_step
#print axioms Study023.root_exponent
#print axioms Study023.inductive_exponent
#print axioms Study023.atom_cost
#print axioms Study023.one_step
#print axioms Study023.list_step
#print axioms Study023.output_rank
#print axioms Study023.whole_output
#print axioms Study023.expected_cost
