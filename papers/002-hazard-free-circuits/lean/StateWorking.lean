import DigitSchedule

/-! Feed the generated keys, reports and initial palette index into
each section. The lists are shared across the full schedule. -/
namespace Hazard.Build.Costed.First
open Fast Public Direct.Flat Direct Packing Emit Recolor Reads ScheduleRows BinaryField.Scan
variable {n k b a m : ℕ} {C U V : Type} [DecidableEq C]

def workWith (t : Keys.Test C (Keys.shadeCost n b))
    (r : Reader (Fin n) C U V) (sc : Schedule n k b)
    (part : Hashes n k → Job (List (Blocks n k b)))
    (p : Plan (Fin n) C U V) (cs : List C) (src : Mem (Fin n)) :=
  let keys := makeKeys t cs p.start (blockLimit k b) k
  let msgs := makeReports k
  let root := findName t p.start cs
  let z := directSchedule t keys.out msgs.out root.out r sc part p cs src []
  Job.mk z (keys.cost+msgs.cost+root.cost)

def listTime (n k b : ℕ) := rowsTime n k b + loop (palette b) (Keys.shadeCost n b)

theorem workWith_ok (t : Keys.Test C (Keys.shadeCost n b))
    (r : Reader (Fin n) C U V) (sc : Schedule n k b)
    (part : Hashes n k → Job (List (Blocks n k b)))
    (p : Plan (Fin n) C U V) (cs : List C) (src : Mem (Fin n)) (hc : cs.length ≤ palette b) :
    (workWith t r sc part p cs src).out = ready t r sc part p cs src [] ∧
    (workWith t r sc part p cs src).cost ≤ listTime n k b := by
  have K := makeKeys_ok t cs p.start hc (blockLimit k b) k
  have M := makeReports_ok k
  have R := findName_ok t p.start cs
  simp only [workWith,K.1,M.1,R.1]
  exact ⟨rfl,Nat.add_le_add (Nat.add_le_add K.2 M.2) (R.2.trans (loop_le hc le_rfl))⟩

theorem lists_small : Small (fun x => listTime x.n x.k (Packing.width x.n)) :=
  rows_small.add (loop_small (width_exp 37) Keys.test_small.1)

end Hazard.Build.Costed.First
