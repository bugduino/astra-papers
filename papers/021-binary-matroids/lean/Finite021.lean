import Applications021
import Mathlib.Tactic.FieldSimp

namespace Applications021
noncomputable section
open Finset Binary021
open scoped Classical
variable {E B X Y : Type} [Fintype E] [Fintype B] [Fintype X]

/-- A concrete positive factorization. The factor index is the row index. -/
theorem strict_exists {A : X → Y → ℝ} {M : ℝ} (hm : 0 ≤ M)
    (lo : ∀ x y, 1 ≤ A x y) (hi : ∀ x y, A x y ≤ M) : Positive A X := by
  let p : ℝ := Fintype.card X
  let C := p * M + 1
  let S := fun y => ∑ x, A x y
  have hp : 0 ≤ p := by unfold p; positivity
  have hc : 0 < C := by unfold C; positivity
  have hcp : 0 < C + p := by positivity
  have h (y) : S y / (C+p) < 1 := by
    apply (div_lt_iff₀ hcp).mpr
    have hu : S y ≤ p * M := by
      simpa [p,S] using (sum_le_sum (s := (univ : Finset X)) (fun x _ => hi x y))
    unfold C
    linarith
  refine ⟨fun j x => (if j = x then 1 else 0) + 1/C,
    fun j y => A j y - S y/(C+p), ?_, fun j y => sub_pos.mpr ((h y).trans_le (lo j y)), ?_⟩
  · intro j x
    dsimp only
    split <;> positivity
  intro x y
  simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
  change A x y = A x y - S y / (C + p) + 1 / C * (S y - p * (S y / (C + p)))
  field_simp
  ring

theorem table_range (x : Bases E B) (y : Nonzero E B) :
    1 ≤ table x y ∧ table x y ≤ Fintype.card (Ground E B) := by
  have hp := table_pos x y
  unfold table at *
  have h : 0 < (x.val \ orthogonal y).card := by exact_mod_cast hp
  constructor
  · exact_mod_cast h
  · exact_mod_cast card_le_univ (x.val \ orthogonal y)

theorem table_strict_exists (E B : Type) [Fintype E] [Fintype B] :
    Positive (table (E := E) (B := B)) (Bases E B) :=
  strict_exists (M := Fintype.card (Ground E B)) (by positivity)
    (fun x y => (table_range x y).1) (fun x y => (table_range x y).2)

end
end Applications021
