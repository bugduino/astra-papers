import LogWidth
import SlackTotal
noncomputable section
namespace Candidate
open Filter

theorem scale_power (h t : ℕ) (c : ℝ) (k : ℕ) :
    (scaleAt h t c ^ k)⁻¹ = ((2^(2*h) : ℕ) : ℝ)^((-k * c) / width t) := by
  let q : ℝ := ((2^(2*h) : ℕ) : ℝ)
  have pos : 0 ≤ q := by unfold q; positivity
  unfold scaleAt
  rw [← Real.rpow_mul_natCast pos,← Real.rpow_neg pos]
  congr 1
  ring

theorem split_count_scale {h t b : ℕ} {c : ℝ} (hc : 0 < c) (hu : 32*c ≤ 1) (hw : 1 ≤ width t)
    (hb : b ≤ ⌊(((2^(2*h) : ℕ) : ℝ)^c)⌋₊) :
    (b:ℝ) * scaleAt h t c ^ 31 ≤ (2^(2*h) : ℕ) := by
  let q : ℝ := ((2^(2*h) : ℕ) : ℝ)
  have one : 1 ≤ q := by
    unfold q
    exact_mod_cast one_le_pow₀ (n := 2*h) (by decide : (1:ℕ) ≤ 2)
  have pos := zero_lt_one.trans_le one
  have B : (b:ℝ) ≤ q^c := (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  change (b:ℝ) * (q ^ (c / width t))^31 ≤ q
  apply (mul_le_mul_of_nonneg_right B (by positivity)).trans
  rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_add pos]
  have H := div_le_self hc.le hw
  exact (Real.rpow_le_rpow_of_exponent_le one (by push_cast; linarith : c + c / width t * ((31:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one q)

theorem scale_estimates {h j t : ℕ} (hh : 6 ≤ h) (size : j+t = Nat.sqrt h)
    {x : ℝ} (hs : (2*(h:ℝ)+1)^(Nat.sqrt h) ≤ x) :
    10 ≤ x ∧ (j:ℝ) ≤ x ∧ (12:ℝ)^j ≤ x ∧
    (2:ℝ)^(2*t)*2^j ≤ x ∧ ((Nat.log 2 (2^(2*h)) : ℝ)+1)^j ≤ x := by
  have H : (6:ℝ) ≤ h := by exact_mod_cast hh
  have he : 12 ≤ 2*(h:ℝ)+1 := by linarith
  have ho : 1 ≤ 2*(h:ℝ)+1 := by linarith
  have R : 1 ≤ Nat.sqrt h := Nat.le_sqrt.mpr (by omega)
  have h1 := (le_self_pow₀ ho (show Nat.sqrt h ≠ 0 by omega)).trans hs
  have jl : (j:ℝ) ≤ h := by
    exact_mod_cast (show j ≤ h by have := Nat.sqrt_le_self h; omega)
  refine ⟨by linarith, by linarith,?_,?_,?_⟩
  · exact (pow_le_pow_left₀ (by norm_num) he j).trans
      ((pow_le_pow_right₀ ho (by omega)).trans hs)
  · rw [← pow_add]
    apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : 2*t+j ≤ 2*Nat.sqrt h))
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ)^2 ≤ 2*h+1) _).trans hs
  · rw [Nat.log_pow (by decide : 1 < 2)]
    push_cast
    exact (pow_le_pow_right₀ ho (by omega)).trans hs

end Candidate
