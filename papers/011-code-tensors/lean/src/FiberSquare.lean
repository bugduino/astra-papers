import ReadWeight
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {r : ℕ}
  (C : HalfCode R A r) {I S U V : Finset R}

theorem fiber_square {W Y : Type} [Fintype W] [Fintype Y] [DecidableEq Y]
    (p : W → Y) (a b : W → ℝ) (hb : ∀ i, 0 ≤ b i) {B : ℝ}
    (h : ∀ y, (∑ i, if p i = y then b i else 0) ≤ B) :
    (∑ y, (∑ i, if p i = y then a i * b i else 0)^2) ≤
      (∑ i, (a i)^2 * b i) * B := by
  let d := fun y i => if p i = y then b i else 0
  have E (y : Y) : (∑ i, if p i = y then a i * b i else 0)^2 ≤
      (∑ i, (a i)^2 * d y i) * B := by
    have pos (i) : 0 ≤ d y i := by unfold d; split <;> simp [hb]
    have K := sum_mul_sq_le_sq_mul_sq univ (fun i => a i * Real.sqrt (d y i))
      (fun i => Real.sqrt (d y i))
    simp only [mul_assoc,Real.mul_self_sqrt (pos _),mul_pow,Real.sq_sqrt (pos _)] at K
    have F := K.trans (mul_le_mul_of_nonneg_left (h y)
      (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pos i)))
    simpa only [d,mul_ite,mul_zero] using F
  apply (sum_le_sum (s := univ) (fun y _ => E y)).trans
  rw [← sum_mul,sum_comm]
  simp [d,← mul_sum]

omit [DecidableEq R] [Fintype A] in
theorem wt_large (u : R → A → ℝ) (size : r ≤ S.card) (y : S → A) :
    C.wtRead u ∅ S y ≤ 1 := by
  unfold wtRead
  by_cases e : ∃ w, C.read S w = y
  · obtain ⟨w,rfl⟩ := e
    simp [(C.determines size).eq_iff]
  · push_neg at e
    simp [e]

def probRow (u : R → A → ℝ) (I : Finset R) :=
  ∀ i ∈ I, (∀ a, 0 ≤ u i a) ∧ (∑ a, u i a) = 1

def rowSq (u : R → A → ℝ) (i : R) := ∑ a, (u i a)^2

omit [Fintype R] [DecidableEq R] [DecidableEq A] in
theorem rowFloor {u : R → A → ℝ} (h : probRow u I) {i : R} (hi : i ∈ I) :
    1 ≤ (Fintype.card A : ℝ) * rowSq u i := by
  have H := sum_mul_sq_le_sq_mul_sq univ (fun _ : A => (1:ℝ)) (u i)
  simpa [rowSq,(h i hi).2] using H

end Candidate.HalfCode
