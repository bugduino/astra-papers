import Slack
noncomputable section
namespace Candidate
variable {x : ℝ} {j t b q : ℕ}

theorem mixed_slack (hx : 10 ≤ x) (hj : (j:ℝ) ≤ x) (ht : (12:ℝ)^j ≤ x)
    (hs : (2:ℝ)^(2*t)*2^j ≤ x) (hl : ((Nat.log 2 q : ℝ)+1)^j ≤ x)
    (hq : 0 < q) (hb : (b:ℝ)*x^31 ≤ q) :
    ∃ d : ℕ, 0 < d ∧ mixedLoss j t b d q ((x^32)⁻¹ * q^t) ≤ (x^2)⁻¹ := by
  let d := ⌈x^10⌉₊
  have pos : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  have E : x^10 ≤ (d:ℝ) := Nat.le_ceil _
  have pd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have pd' : (d:ℝ) + 1 ≤ x^11 := by
    have H : (d:ℝ) < x^10 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [pow_succ]
    nlinarith [one_le_pow₀ (n := 10) one]
  have low : (4:ℝ)^j ≤ x :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ 12) j).trans ht
  have A := first_error hx hj ht (by exact_mod_cast hq) hb
  have B := second_error (t := t) hx pd' low q hq
  have C := third_error hx E hs
  have L : levelCost j t b d q ((x^32)⁻¹ * q^t) * x^9 ≤ 10 := by
    unfold levelCost
    linarith
  have G := levelCost_nn (B := b) (t := t) (d := d) (q := q) (j := j)
    (v := (x^32)⁻¹ * q^t) (by positivity)
  refine ⟨d,pd,?_⟩
  let Z := levelCost j t b d q ((x^32)⁻¹ * q^t)
  rw [← one_div (x^2),le_div_iff₀ (pow_pos pos _),mixedLoss]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hl 2) (mul_le_mul_of_nonneg_right low G)
      (mul_nonneg (by positivity) G) (by positivity)) (by positivity)) _
  have R : Z * x^9 ≤ x^4 := L.trans (hx.trans (le_self_pow₀ one (by decide)))
  apply le_of_mul_le_mul_right _ (pow_pos pos 4)
  change x^2 * (x * Z) * x^2 * x^4 ≤ _
  rw [one_mul]
  exact le_trans (le_of_eq (by ring)) R
end Candidate
