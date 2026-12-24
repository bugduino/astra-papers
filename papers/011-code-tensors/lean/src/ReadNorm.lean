import ReadSquare
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {r : ℕ}
  (C : HalfCode R A r) {I S U V : Finset R}

variable [Nonempty A] {u : R → A → ℝ} {t : ℕ}

def margProb (u : R → A → ℝ) (I : Finset R) (S : Finset R) (y : S → A) : ℝ :=
  C.wtRead u I S y / (Fintype.card A : ℝ)^(r-I.card)

def margSq (u : R → A → ℝ) (I : Finset R) (S : Finset R) : ℝ :=
  ∑ y, (C.margProb u I S y)^2

omit [Nonempty A] in
theorem marg_nn (u : R → A → ℝ) (I S : Finset R) :
    0 ≤ C.margSq u I S := sum_nonneg fun _ _ => sq_nonneg _

theorem marg_scaled (p : probRow u I) (h : I.card+t=r) (d : Disjoint S I)
    (hu : U ⊆ I) (c : U.card = min I.card (S.card-t)) :
    (Fintype.card A : ℝ)^S.card * C.margSq u I S ≤
      (Fintype.card A : ℝ)^(S.card-r) * ∏ i ∈ U, (Fintype.card A : ℝ) * rowSq u i := by
  let q : ℝ := Fintype.card A
  have pq : 0 < q := by unfold q; positivity
  have E := C.wt_sq p h d hu c
  simp only [margSq,margProb,div_pow]
  simp only [div_eq_mul_inv,← sum_mul,show r-I.card = t by omega,
    prod_mul_distrib,prod_const]
  rw [← div_eq_mul_inv,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left E (by positivity : 0 ≤ q^S.card)).trans (le_of_eq ?_)
  have V : q^(S.card+t+(t-S.card)) = q^(S.card-r+U.card+(t+t)) := by
    congr 1; omega
  simp only [pow_add] at V
  change q^S.card * ((∏ i ∈ U, rowSq u i) * q^t * q^(t-S.card)) =
    q^(S.card-r) * (q^U.card * ∏ i ∈ U, rowSq u i) * (q^t)^2
  linear_combination (∏ i ∈ U, rowSq u i) * V

end Candidate.HalfCode
