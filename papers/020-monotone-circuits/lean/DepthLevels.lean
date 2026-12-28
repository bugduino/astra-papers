import DepthArithmetic
import IndexTransport

/-! Parameters of consecutive restorations. The rows have a fixed
power ratio. The column rates have ratio 1+x⁻⁶ at each step. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real Lifting
open scoped Classical
variable {G τ x m a ν D : ℝ} {K H N L n t J k i : ℕ}

def rowLevel (m a : ℝ) (k i : ℕ) := m^(a + a/((k:ℝ)+1) * (i+1:ℝ))

def colLevel (b x : ℝ) (k i : ℕ) := b / (1 + (x^6)⁻¹)^(k+1-i)

lemma row_top (m a : ℝ) (k : ℕ) : rowLevel m a k k = m^(2*a) := by
  rw [rowLevel,div_mul_cancel₀ _ (by positivity)]
  ring_nf

lemma row_ge (hm : 1 < m) (ha : 0 < a) (k i : ℕ) :
    m^a ≤ rowLevel m a k i :=
  rpow_le_rpow_of_exponent_le hm.le (le_add_of_nonneg_right (by positivity))

lemma row_mono (hm : 1 < m) (ha : 0 < a) (k : ℕ) :
    Monotone (rowLevel m a k) := by
  intro i j hij
  apply rpow_le_rpow_of_exponent_le hm.le
  gcongr

lemma row_small (hm : 1 < m) (ha : 0 < a)
    (hx : x = m^(a/192)) (hxl : 128 ≤ x)
    (hr : 2 ≤ m^(a/((k:ℝ)+1))) (i : ℕ) :
    x^192 ≤ rowLevel m a k i ∧
    m^a ≤ rowLevel m a k i * (1-(x^96)⁻¹) := by
  have hp : 0 < m := by linarith
  have hx' : 0 < x := by linarith
  have hi : (x^96)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((show 2 ≤ x by linarith).trans (by
        simpa using pow_le_pow_right₀ (by linarith : 1 ≤ x) (show 1 ≤ 96 by decide)))
  have hb : 2*m^a ≤ rowLevel m a k i := by
    refine le_trans ?_ (row_mono hm ha k (Nat.zero_le i))
    rw [rowLevel,Nat.cast_zero,zero_add,mul_one,rpow_add hp,mul_comm]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  rw [← power_scale hm hx 192 (y:=a) (by push_cast; ring)]
  have he := row_ge hm ha k i
  exact ⟨he,by linarith [mul_le_mul_of_nonneg_left hi (le_trans (by positivity) he)]⟩

lemma row_budget (hm : 1 < m) (ha : 0 < a)
    (hn : (N:ℝ) ≤ m^D) (hN : 2 ≤ N)
    (hH : D*100 ≤ a/((k:ℝ)+1)*H) (i L : ℕ) :
    Budget (rowLevel m a k (i+1)) (rowLevel m a k i) (cut N (100*L)) (H*L) := by
  have hp : 0 < m := by linarith
  unfold Budget cut rowLevel
  rw [← div_eq_inv_mul,one_lt_div (by positivity),← rpow_sub hp,
    ← rpow_mul_natCast (by positivity)]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hn _) ?_
  rw [← rpow_mul_natCast hp.le]
  apply rpow_lt_rpow_of_exponent_lt hm
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α:=ℝ) L),
    show (0:ℝ) < a/((k:ℝ)+1) by positivity]


variable {b : ℝ}

lemma col_top (b x : ℝ) (k : ℕ) :
    colLevel b x k k = b/(1+(x^6)⁻¹) := by simp [colLevel]

lemma col_ratio (hb : 0 < b) (hx : 1 ≤ x) (hi : i < k) :
    colLevel b x k (i+1) / colLevel b x k i = 1+(x^6)⁻¹ := by
  have hp := zero_lt_one.trans_le hx
  rw [colLevel,colLevel,show k+1-i = (k+1-(i+1))+1 by omega,pow_succ]
  have h (z c : ℝ) (hz : 0 < z) (hc : 0 < c) : b/z / (b/(z*c)) = c := by field_simp; ring
  exact h _ _ (by positivity) (by positivity)

lemma col_unit (hb : 0 < b) (hx : 1 ≤ x) (hi : i ≤ k) :
    1+(x^6)⁻¹ ≤ b / colLevel b x k i := by
  have hp := zero_lt_one.trans_le hx
  rw [colLevel,div_div_eq_mul_div,mul_div_cancel_left₀ _ hb.ne']
  simpa only [pow_one] using pow_le_pow_right₀
    (le_add_of_nonneg_right (by positivity) : 1 ≤ 1+(x^6)⁻¹) (show 1 ≤ k+1-i by omega)

lemma col_bounds (hb : 0 < b) (hm : 1 < m) (hx : x = m^(a/192))
    (hv : ν < a/192) (hxl : 1 ≤ x) (hk : (k:ℝ)+1 ≤ x) (i : ℕ) :
    b/exp (m^(-ν)) ≤ colLevel b x k i ∧ colLevel b x k i ≤ b := by
  have hp := zero_lt_one.trans_le hxl
  have hm' := zero_lt_one.trans hm
  have h₁ : 1 ≤ 1+(x^6)⁻¹ := le_add_of_nonneg_right (by positivity)
  have h₂ : x⁻¹ ≤ m^(-ν) := by
    rw [hx,← rpow_neg hm'.le]
    exact rpow_le_rpow_of_exponent_le hm.le (by linarith)
  refine ⟨div_le_div_of_nonneg_left hb.le (by positivity) ?_,
    div_le_self hb.le (one_le_pow₀ h₁)⟩
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  have hi : ((k+1-i:ℕ):ℝ) ≤ x := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (by push_cast; exact hk)
  have he : log (1+(x^6)⁻¹) ≤ (x^6)⁻¹ := by
    simpa using log_le_sub_one_of_pos (show 0 < 1+(x^6)⁻¹ by positivity)
  have hh : (x^6)⁻¹ ≤ (x^2)⁻¹ := inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hxl (by decide))
  exact (mul_le_mul hi (he.trans hh) (log_nonneg h₁) hp.le).trans
    ((show x*(x^2)⁻¹ = x⁻¹ by field_simp; ring).le.trans h₂)

end Comparison.Depth
