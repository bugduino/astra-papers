import SignedMoving
import LossRate
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical

theorem absorb_productLoss {h t j : ℕ} (hh : 1 ≤ h) (hj : j+t=Nat.sqrt h)
    {β : ℝ} (hb : 9 ≤ β/2*t) :
    let q := 2^(2*h)
    productLoss q (2*t) j * ((q : ℝ)^(-β*t) * (q : ℝ)^t) ≤
      (q : ℝ)^(-(β/2)*t) * (q : ℝ)^t := by
  intro q
  have one : (1:ℝ) ≤ q := by
    exact_mod_cast one_le_pow₀ (n := 2*h) (by decide : (1:ℕ) ≤ 2)
  have pos := zero_lt_one.trans_le one
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have B : productLoss q (2*t) j ≤ (q : ℝ)^(β/2*t) := by
    apply (productLoss_bound hh hj).trans
    change (q : ℝ)^(9:ℕ) ≤ _
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one (by push_cast; exact hb)
  apply (mul_le_mul_of_nonneg_right B (by positivity : 0 ≤ (q:ℝ)^(-β*t))).trans
  rw [← Real.rpow_add pos,show β/2*t + -β*t = -(β/2)*t by ring]

/-- Every part of the transfer from a signed full-code estimate for
uncontracted arithmetic inputs to the full Stage 535 statement. -/
theorem goal535_of_signed (prior : SignedMoving) : Goal535 := by
  intro A hA
  obtain ⟨β,hβ,t₀,h₀,H⟩ := prior (A+1) (by linarith)
  refine ⟨β/2,by positivity,max (max t₀ 1) ⌈9/(β/2)⌉₊,max h₀ 1,
    by omega,?_⟩
  intro h hh r q C t I ht hi u x hx
  have T : t ≤ Nat.sqrt h := by unfold r at hi; omega
  have one : (1:ℝ) ≤ q := by
    exact_mod_cast one_le_pow₀ (n := 2*h) (by decide : (1:ℕ) ≤ 2)
  have qpos := zero_lt_one.trans_le one
  have B : 9 ≤ β/2*t := by
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < β/2)]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have ppos : 0 ≤ (q : ℝ)^(-β*t) * (q : ℝ)^t := by positivity
  apply C.finite535 hi (by omega) ppos _ _ u x hx
  · intro L fi de size y hy
    apply signed_to_partial (h := h) (by omega) T size y (mul_nonneg ppos (mass_nn _))
    apply H h (by omega) t (by omega) T L size y
    apply arith_enlarge _ _ hy
    · exact stationary_budget (by unfold r at hi; omega) le_rfl
    · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one
        (mul_le_mul_of_nonneg_right (by linarith : β/2 ≤ β) (Nat.cast_nonneg _)))
  · rw [Fintype.card_fin]
    exact absorb_productLoss (by omega : 1 ≤ h) hi B
end Candidate
