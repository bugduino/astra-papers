import Study021
import Lean

/-! Inspect the checked environment using the same dependency traversal
as #print axioms. The shared visited set allows us to check every safe
local declaration, including private proofs, in a single pass. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let names := "Applications021 Average021 Binary021 Cells021 Character021 Concentration021 Core021 Cube021 CubeCases021 DNF021 Delete021 Engine021 Equations021 Exact021 Features021 Finite021 Groups021 Guard021 Invert021 Lift021 Local021 Outer021 Pair021 Pairing021 Params021 Parts021 Patterns021 Ranks021 Rate021 Rectangle021 Restore021 Scales021 Sparse021 Support021 Toggle021 Walsh021 Study021".splitOn " "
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
#print axioms Applications021.family
#print axioms Applications021.Results.base_superpoly
#print axioms Applications021.Results.separation_superpoly
#print axioms Applications021.Results.strict_superpoly
#print axioms Applications021.Results.shift_superpoly
#print axioms Applications021.Results.rate_lower
#print axioms StrictRank.obstruction
#print axioms StrictRank.support
#print axioms Lift021.factor_free
#print axioms CubeCases021.ordinary
#print axioms CubeCases021.protected_lower
#print axioms CubeCases021.shift_lower
#print axioms CubeCases021.strict_lower
#print axioms CubeCases021.lp_lower
#print axioms CubeCases021.lp_log
#print axioms CubeCases021.lp_superpoly
#print axioms CubeCases021.strict_superpoly
#print axioms DNF021.cube_tautology
#print axioms DNF021.cube_size
#print axioms DNF021.cube_listing
#print axioms DNF021.tensor_lower
#print axioms DNF021.tensor_superpoly
#print axioms StrictRank.score_bound
#print axioms StrictRank.support_deleted
#print axioms Applications021.spanning_mono
#print axioms Applications021.Results.promise
#print axioms Applications021.Results.outer
#print axioms Applications021.table_strict_exists
#print axioms Exact021.table_rank
#print axioms Exact021.nonnegative_lower
