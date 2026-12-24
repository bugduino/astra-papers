import BalancedMoving
import FromSigned
import FullDistance

noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical

theorem goalZero_of_signed (prior : SignedMoving) : GoalZero := by
  intro A hA
  obtain ⟨α,hα,t₀,h₀,H⟩ := prior (A+1) (by linarith)
  refine ⟨α/8,by positivity,2*t₀+2,max h₀ 1,?_⟩
  intro h hh r q R Q G C I _ hi hbig P a hP x hx
  let m := Iᶜ.card
  let t := m/2
  have E : m = 2*r - I.card := by unfold m; rw [card_compl,C.size]
  have ht : t₀ ≤ t := by unfold t m; omega
  have tr : t ≤ Nat.sqrt h := by change t ≤ r; unfold t; omega
  have mt : (m:ℝ) ≤ 4*t := by exact_mod_cast (show m ≤ 4*t by unfold t m; omega)
  have one : (1:ℝ) ≤ q := by
    exact_mod_cast one_le_pow₀ (n := 2*h) (by decide : (1:ℕ) ≤ 2)
  have qpos := zero_lt_one.trans_le one
  obtain ⟨D,hD,size,even⟩ := C.balanced_fix hi P hP
  apply (pow_le_pow_left₀ (norm_nonneg _) (cross_le _ _) 2).trans
  apply C.pin_moving hi P a D size even _ x hx
  intro L fi de sz y hy
  have hc : Fintype.card Q = q := Fintype.card_fin _
  rw [hc]
  have H' : (α/8) * (m:ℝ) ≤ α*t := by nlinarith
  have hcnt := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one H')
  have small : D.card ≤ Nat.sqrt h := hD.trans (Nat.le_sqrt.mpr (by omega))
  have C' := H h (by omega) t ht tr L sz y (arith_enlarge (stationary_budget small le_rfl) hcnt hy)
  have pos : 0 ≤ (q : ℝ)^(-α*t) * (q : ℝ)^t * mass y :=
    mul_nonneg (by positivity) (mass_nn _)
  have T := signed_to_partial (h := h) (by omega) tr sz y pos C'
  intro W hw
  apply (T W hw).trans
  apply mul_le_mul_of_nonneg_right _ (mass_nn _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le one
  change -α*t ≤ -2*(α/8)*(m:ℝ)
  nlinarith

theorem goal552_of_signed (prior : SignedMoving) : Goal552 :=
  from_zero (goalZero_of_signed prior)

theorem goal551_of_signed (prior : SignedMoving) : Goal551 :=
  distance_from_full (uncompressed_from535 (goal535_of_signed prior))

theorem diagonal_of_signed (prior : SignedMoving) : Absolute551 :=
  absolute_from_full (uncompressed_from535 (goal535_of_signed prior))

end Candidate
