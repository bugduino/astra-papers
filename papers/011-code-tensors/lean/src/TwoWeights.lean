import PolyRate
import Mathlib.Data.Real.Sqrt
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

/-- An amplitude comparison for the words kept in a tile expansion. -/
theorem square_split {p d : ℝ} (hd : 0 ≤ d) (hp : p ≤ 1) (gap : 4*d < p) :
    Real.sqrt (p*d) + Real.sqrt (1-p) < 1 := by
  have pos : 0 < p := by linarith
  have h : Real.sqrt (p*d) < p/2 := by
    apply (Real.sqrt_lt' (by positivity : 0 < p/2)).2
    nlinarith
  have j : Real.sqrt (1-p) ≤ 1-p/2 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> nlinarith [sq_nonneg p]
  linarith

theorem amplify {f d : ℝ} (hd : 0 ≤ d) (hf : f ≤ 1) (gap : d < f) :
    ∃ k : ℕ, 0 < k ∧ Real.sqrt (f^k * d^k) + Real.sqrt (1-f^k) < 1 := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 4*d^k < f^k := by
    by_contra! h
    apply (not_le.mpr gap)
    apply remove_poly (hd.trans gap.le) hd (by norm_num : (0:ℝ) ≤ 4) 0
    exact Eventually.of_forall fun n => by simpa using h n
  exact ⟨k,Nat.pos_of_ne_zero (fun e => by rw [e] at hk; norm_num at hk),
    square_split (pow_nonneg hd _) (pow_le_one₀ (hd.trans gap.le) hf) hk⟩

def weight {ι : Type} [Fintype ι] (a b : ℝ) (s : ι → Bool) :=
  ∏ i, if s i then a else b

theorem weight_nn {ι : Type} [Fintype ι] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ι → Bool) :
    0 ≤ weight a b s := prod_nonneg fun _ _ => by split <;> assumption

theorem geometric_sum (ι : Type) [Fintype ι] {p d : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 0 ≤ d) :
    ∑ s : ι → Bool, Real.sqrt (weight p (1-p) s * weight d 1 s) =
      (Real.sqrt (p*d) + Real.sqrt (1-p))^Fintype.card ι := by
  let v (_i : ι) (b : Bool) := if b then Real.sqrt (p*d) else Real.sqrt (1-p)
  have E := Fintype.prod_sum (κ := fun _ : ι => Bool) v
  have G (i : ι) : ∑ b, v i b = Real.sqrt (p*d) + Real.sqrt (1-p) := by
    simp [v,Fintype.sum_bool,add_comm]
  simp_rw [G,prod_const,card_univ] at E
  rw [E]
  apply sum_congr rfl
  intro s _
  apply (Real.sqrt_eq_iff_eq_sq
    (mul_nonneg (weight_nn hp (sub_nonneg.mpr hu) _) (weight_nn hd zero_le_one _))
    (prod_nonneg fun i _ => by unfold v; split <;> positivity)).2
  rw [weight,weight,← prod_mul_distrib,← prod_pow]
  apply prod_congr rfl
  intro i _
  cases h : s i <;> simp [v,h,Real.sq_sqrt (sub_nonneg.mpr hu),Real.sq_sqrt (mul_nonneg hp hd)]
end Candidate.Box
