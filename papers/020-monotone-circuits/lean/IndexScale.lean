import IndexColumns
import CliqueLimit

/-! Scale separation and the width inequality for every positive width. -/
noncomputable section
namespace Comparison.Lifting
open Finset Depth Real
open scoped Classical
variable {m x a D G G₁ r ε : ℝ} {w k s N : ℕ}

theorem sample_cost (hx : 32 ≤ x) (hl : (Frag.rounds N:ℝ)*2^25 ≤ x)
    (hr : (x^24)⁻¹ ≤ r) :
    (Frag.rounds N : ℝ)*2^24 ≤ r*(((x^192*(1/2))⁻¹ + (x^48)⁻¹)⁻¹ * (1/2)) ∧
    (Frag.rounds N : ℝ)*2^24 ≤ r*x^192 := by
  have hp : 0 < x := by linarith
  have hs : 1 ≤ x := by linarith
  have hh : (x^192*(1/2))⁻¹ + (x^48)⁻¹ ≤ 3 / x^48 := by
    have hh := inv_anti₀ (by positivity) (pow_le_pow_right₀ hs (show 48 ≤ 192 by decide))
    rw [mul_inv,div_eq_mul_inv (3:ℝ),inv_div,div_one]
    linarith
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have h1 : (Frag.rounds N:ℝ)*2^24 ≤ x/2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Frag.rounds N)]
  have he : x/2 ≤ (x^24)⁻¹*(x^48/3*(1/2)) := by
    have hi : x ≤ x^24 := by simpa using pow_le_pow_right₀ hs (show 1 ≤ 24 by decide)
    have hi' : x*3 ≤ x^24 := by
      have hx2 := pow_le_pow_right₀ hs (show 2 ≤ 24 by decide)
      nlinarith
    exact le_trans (by linarith : x/2 ≤ x^24/6) (le_of_eq (by field_simp; ring))
  have hc := (h1.trans he).trans (mul_le_mul_of_nonneg_right hr (by positivity))
  constructor
  · have hb := inv_anti₀ (by positivity) hh
    rw [inv_div] at hb
    exact hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (by norm_num)) hr'.le)
  · apply hc.trans
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith [show 0 ≤ x^48 by positivity] :
      x^48/3*(1/2) ≤ x^48) (pow_le_pow_right₀ hs (by decide))) hr'.le

theorem initial_row (hm : 1 < m) (ha : a < 1/8) (hx : 32 ≤ x) (h : x = m^(a/192)) :
    m^a ≤ m*(1-(x^6)⁻¹) := by
  have h1 : (x^6)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show 2 ≤ x by linarith).trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide : 1 ≤ 6)))
  have hp : 0 < m := by linarith
  have hx' : 2 ≤ m^(1-a) := by
    rw [h] at hx
    exact le_trans (by linarith : 2 ≤ m^(a/192))
      (rpow_le_rpow_of_exponent_le hm.le (by linarith))
  rw [rpow_sub hp,rpow_one,le_div_iff₀ (by positivity)] at hx'
  linarith [mul_le_mul_of_nonneg_left h1 hp.le]

theorem tiny_overhead (hm : 1 < m) (ha : 0 < a) (hε : 8*a ≤ ε)
    (hx : x = m^(a/192)) (hw : 0 < w) (h : (s:ℝ) < m^((1-ε)*w)) :
    (s:ℝ)*loss m a w ≤ (x^6)⁻¹ := by
  have hp : 0 < m := by linarith
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hw
  unfold loss
  apply (mul_le_mul_of_nonneg_right h.le (by positivity)).trans
  rw [← div_eq_mul_inv,← rpow_sub hp,← power_scale hm hx 6
      (show a/192*(6:ℕ) = a/32 by push_cast; ring),← rpow_neg hp.le]
  apply rpow_le_rpow_of_exponent_le hm.le
  nlinarith [mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg w)]

variable {I M B A L : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [Fintype B] [Nonempty M] [Nonempty B] [Fintype L]

def switchWidth (w : ℕ) (x : ℝ) := ⌊(w:ℝ)/(x^12)⌋₊
def colWidth (w : ℕ) (x : ℝ) := ⌊(w:ℝ)*x^8⌋₊
def fixedWidth (w : ℕ) (x : ℝ) := ⌊(w:ℝ)*x^12⌋₊
