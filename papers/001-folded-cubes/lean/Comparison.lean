import Bounds

/-! The earlier uniform bound in §4 is strictly larger for every k ≥ 3. -/
namespace CubeBound
noncomputable section
open Fold

def central (r : ℕ) := Nat.choose (2*r) r

private theorem next (r : ℕ) :
    central (r+1) = 2 * (central r + Nat.choose (2*r) (r+1)) := by
  have h := Nat.choose_symm (n := 2*r+1) (k := r) (by omega)
  rw [show 2*r+1-r = r+1 by omega] at h
  unfold central
  rw [show 2*(r+1) = 2*r+1+1 by omega, Nat.choose_succ_succ',
    ← h, Nat.choose_succ_succ']
  omega

theorem central_le (r : ℕ) : 2^r ≤ central r := by
  induction r with
  | zero => decide
  | succ r ih => rw [next, pow_succ]; omega

theorem central_strict {r : ℕ} (h : 2 ≤ r) : 2^r < central r := by
  cases r with
  | zero => omega
  | succ r =>
    have hp : 0 < (2*r).choose (r+1) := Nat.choose_pos (by omega)
    have hl := central_le r
    rw [next, pow_succ]
    omega

/-- Twice the former storage upper bound. -/
def earlier (k : ℕ) := 4^k + central (k/2) * central (k-k/2)

theorem improved {k : ℕ} (hk : 3 ≤ k) : 4^k + 2^k < earlier k := by
  unfold earlier
  apply Nat.add_lt_add_left
  calc
    2^k = 2^(k/2) * 2^(k-k/2) := by rw [← pow_add, show k/2 + (k-k/2) = k by omega]
    _ < 2^(k/2) * central (k-k/2) :=
      Nat.mul_lt_mul_of_pos_left (central_strict (by omega)) (by positivity)
    _ ≤ _ := Nat.mul_le_mul_right _ (central_le _)

/-- No storage code can attain the previous uniform bound above dimension 5. -/
theorem no_attainment {k : ℕ} (hk : 3 ≤ k) {Q : Type} [Fintype Q]
    (q : 1 < Fintype.card Q) {C : Set (V k → Q)} (h : StorageCode k C) :
    symbols (Fintype.card Q) (Nat.card C) < (earlier k : ℝ) / 2 := by
  refine lt_of_le_of_lt (storage_symbols q h) ?_
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact_mod_cast improved hk

theorem first_cases :
    earlier 1 = 6 ∧ earlier 2 = 20 ∧ earlier 3 = 76 ∧
    4^3 + 2^3 = (2 * 36 : ℕ) ∧ 4^3 - 2^3 = (2 * 28 : ℕ) := by decide

#print axioms no_attainment
#print axioms first_cases
end
end CubeBound
