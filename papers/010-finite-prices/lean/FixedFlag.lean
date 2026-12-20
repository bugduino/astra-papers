import FixedLaw
namespace Astra.Finite.Fixed
noncomputable section
open Classical Finset CNF
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
variable {i L B : ℕ}

def factor (L : ℕ) := 2^180*(CNF.width L+1+CNF.width (4*L))
def index (L : ℕ) := Nat.findGreatest (fun i => factor L * dist i ≤ L) L
def count (i : ℕ) := Fintype.card (Labels i)*groupCost + Fintype.card (Output i)
lemma count_max (i : ℕ) : count i ≤ 2^165*dist i := by
  have hh : groupCost ≤ 2^35 := by decide
  unfold count
  rw [number,amount]
  unfold classes
  have := Nat.mul_le_mul_left (30*2^123*dist i) hh
  omega

lemma factor_low (L : ℕ) : 2^180 ≤ factor L := by unfold factor; omega

lemma index_spec (big : factor L * dist 0 ≤ L) :
    factor L * dist (index L) ≤ L ∧ L < factor L * (2^84*dist (index L)) := by
  let p := fun i => factor L * dist i ≤ L
  have low (j : ℕ) : j ≤ factor L * dist j := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by have := factor_low L; omega))
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by unfold units; positivity))
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨Nat.findGreatest_spec (P:=p) (Nat.zero_le _) big,?_⟩
  rw [show 2^84*dist (index L) = dist (index L+1) by
    unfold dist; rw [mul_add,mul_one,pow_add]; ring]
  by_contra! h
  have hh : index L+1 ≤ index L := Nat.le_findGreatest (P:=p)
    ((low _).trans h) h
  omega

lemma budget (space : factor L * dist i ≤ L) :
    M i ≤ L ∧ Fintype.card (Bits i) + 3*count i ≤ 4*L ∧ need L (count i) ≤ L := by
  have he := (Nat.mul_le_mul_right (dist i) (factor_low L)).trans space
  have hc := count_max i
  rw [whole]
  unfold M
  refine ⟨by omega,by omega,?_⟩
  have ht := Nat.mul_le_mul_right (stride L) hc
  refine (Nat.add_le_add_left ht (front L)).trans (le_trans ?_ space)
  have f := Nat.le_mul_of_pos_right (CNF.width L) (pos i)
  unfold front stride factor
  nlinarith only [f,Nat.zero_le (CNF.width L),Nat.zero_le (dist i),Nat.zero_le (dist i*CNF.width (4*L))]

end
end Astra.Finite.Fixed
