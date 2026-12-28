import FragTests

/-! Paying the adaptive splitting cost and bounding long branches.
The case of large changes of measure uses the marked-set budget.
The loss target is independent of the change of measure. -/
noncomputable section
namespace Frag.Slow
open Comparison Comparison.Depth Filter
open Real (log exp)
variable {p b c x ε z : ℝ} {u k j l : ℕ}

lemma split_cost (hp : 0 < p) (hp1 : p ≤ 1) (hb : 1 ≤ b) (_hx : 0 ≤ x)
    (hu : (u:ℝ)*(p*b) ≤ x) (hj : 1 ≤ (j:ℝ)*x) :
    2*((1-p+p*b)^(u*j) * exp (-3*x)^j) ≤ Real.sqrt (exp (-log 2*x)^j) := by
  have hb' : 0 < b := by linarith
  have hpos : 0 < 1-p+p*b := add_pos_of_nonneg_of_pos (by linarith) (by positivity)
  have he : log (1-p+p*b) ≤ p*b := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hu' := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg u)).trans hu
  have hh := mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg j)
  have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he' : (j:ℝ)*x * log 2 ≤ (j:ℝ)*x :=
    mul_le_of_le_one_right (by positivity) h2
  rw [Real.le_sqrt (by positivity) (by positivity),
    ← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]
  push_cast
  linarith

lemma discard_cost (hc : 0 < c) (hε : 0 < ε) (hx : 0 ≤ x) (hz : z ≤ 1)
    (hu : 0 < u) (hj : 1 ≤ (j:ℝ)*x) (hl : l < u*j)
    (he : (7+2*|log ε|)*x ≤ z/2) (hscale : 2*u*log c ≤ z*l) :
    (2*c)*(1-z)^j ≤ (ε*exp (-3*x)^j)^2 := by
  have hpos := (mul_nonneg (show (0:ℝ) ≤ 7+2*|log ε| by positivity) hx).trans he
  have hz' : 0 ≤ z := by linarith
  have h2 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : (l:ℝ) ≤ u*(j:ℝ) := by exact_mod_cast hl.le
  have hu' : 0 < (u:ℝ) := by positivity
  have hprice : 2 * log c ≤ z*j := by
    apply le_of_mul_le_mul_left _ hu'
    linarith [mul_le_mul_of_nonneg_left hh hz']
  have hhit := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg j)
  have hpen := mul_le_mul_of_nonneg_left hj (abs_nonneg (log ε))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hz)
    (show 1-z ≤ exp (-z) by linarith [Real.add_one_le_exp (-z)]) j) (by positivity : 0 ≤ 2*c)).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by norm_num) hc.ne',Real.log_pow,Real.log_exp,
    Real.log_pow,Real.log_mul hε.ne' (by positivity),Real.log_pow,Real.log_exp]
  push_cast
  linarith [neg_le_abs (log ε)]

theorem thin_cost {B : Type} [Fintype B] [Nonempty B] {m δ r : ℝ}
    (hm : 0 < m) (hp : 0 < p) (hp1 : p ≤ 1) (hr : r ≤ 1) (hr' : 0 ≤ r)
    (hc : 0 < c) (hε : 0 < ε) (hu : 0 < u)
    (hsmall : (u:ℝ)*(p*Fintype.card B) ≤ m^(-δ))
    (he : (7+2*|log ε|)*m^(-δ) ≤ (r/Fintype.card B)^u/2)
    (hscale : 2*u*log c ≤ (r/Fintype.card B)^u*l) :
    ThinCost B u ⌈m^δ⌉₊ l r c p ε (weakRate m δ) := by
  have hj (j : ℕ) (hj : ⌈m^δ⌉₊ ≤ j) : 1 ≤ (j:ℝ)*m^(-δ) := by
    rw [Real.rpow_neg hm.le,← div_eq_mul_inv,one_le_div (by positivity)]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hb : (1:ℝ) ≤ Fintype.card B := by exact_mod_cast Fintype.card_pos
  refine ⟨hp,hp1,Real.exp_pos _,Nat.ceil_pos.mpr (by positivity),
    exp (-3*m^(-δ)),(Real.exp_pos _).le,fun j h => split_cost hp hp1 hb (by positivity) hsmall
      (hj j h),?_⟩
  intro j h h'
  exact discard_cost hc hε (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (hr.trans hb)))
    hu (hj j h) h' he hscale

end Frag.Slow
