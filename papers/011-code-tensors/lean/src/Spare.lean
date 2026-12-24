import Selection
import Operator

noncomputable section
namespace Candidate
open Finset
open scoped Classical

theorem spare {R Q : Type} (u : R → Q → ℂ) (N : R → ℝ)
    (W : Finset R) {θ : ℝ} (hθ : 0 ≤ θ)
    (hw : ∀ i ∈ W, 0 ≤ N i) (h : 1 ≤ ∏ i ∈ W, θ * N i)
    (cap : ∀ i ∈ W, ∀ b, ‖u i b‖^2 * N i ≤ 4) (x : R → Q) :
    HalfCode.block u W x ^ 2 ≤ 4^W.card * θ^W.card := by
  let B := HalfCode.block u W x
  have E := le_mul_of_one_le_right (sq_nonneg B) h
  apply E.trans
  unfold B; rw [HalfCode.block,← prod_pow,← prod_mul_distrib]
  rw [← mul_pow,← prod_const]
  apply prod_le_prod
  · intro i hi
    exact mul_nonneg (sq_nonneg _) (mul_nonneg hθ (hw i hi))
  · intro i hi
    have H := mul_le_mul_of_nonneg_right (cap i hi (x i)) hθ
    linarith

theorem exponents {q θ : ℝ} {w j l d t : ℕ} (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hq : 1 ≤ q) (hl : 1 ≤ θ*q) (hw : w ≤ j)
    (hd : d+1 ≤ t) (hx : l+d+1 ≤ t+w) :
    q * (4^w * θ^w * q^d) ≤ 4^j * θ^l * q^t := by
  let k := t - (d+1)
  have hk : l ≤ w+k := by unfold k; omega
  have H := pow_le_pow_of_le_one ht ht' hk
  rw [pow_add] at H
  have b : θ^w ≤ θ^l*q^k := by
    calc
      _ ≤ θ^w * (θ*q)^k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
      _ = θ^w * θ^k * q^k := by rw [mul_pow,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right H (by positivity)
  have c := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hw) b (by positivity)
    (by positivity)
  have f := mul_le_mul_of_nonneg_right c (show 0 ≤ q^(d+1) by positivity)
  rw [show t = k+(d+1) by unfold k; omega,pow_add]
  rw [pow_succ] at f
  rw [pow_succ]
  linarith

end Candidate
