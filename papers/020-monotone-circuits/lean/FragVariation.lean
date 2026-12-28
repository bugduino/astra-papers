import FragEvent
import SparseLaw

/-! A finite total-variation bound via Hellinger distance. -/
noncomputable section
namespace Frag
open Finset
open Real (log sqrt)
variable {X Y : Type} [Fintype X] [Fintype Y]

lemma hellinger {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (sqrt a - sqrt b)^2 ≤ a * log (a/b) - a + b := by
  rcases ha.eq_or_lt with he|ha
  · simp [← he,hb.le]
  have ha' := Real.sqrt_pos.mpr ha
  have hb' := Real.sqrt_pos.mpr hb
  have h := Real.log_le_sub_one_of_pos (div_pos hb' ha')
  rw [Real.log_div hb'.ne' ha'.ne',Real.log_sqrt hb.le,Real.log_sqrt ha.le] at h
  have hh := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub _ (_/_ ) (1:ℝ),← mul_div_assoc _ (sqrt b),show a * sqrt b / sqrt a = sqrt a * sqrt b by
    rw [div_eq_iff ha'.ne',mul_right_comm _ (sqrt b),Real.mul_self_sqrt ha.le]] at hh
  rw [Real.log_div ha.ne' hb.ne']
  nlinarith [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]

lemma variation {a b : X → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i)
    (hma : ∑ i, a i = 1) (hmb : ∑ i, b i = 1) {δ : ℝ} (hd : 0 < δ)
    (hk : Sparse.kl a b ≤ δ^2) :
    1-2*δ ≤ ∑ i, min (a i) (b i) := by
  have h (i : X) : δ * (a i - min (a i) (b i)) ≤
      δ^2 * a i + (a i * log (a i/b i) - a i + b i) := by
    refine le_trans ?_ (add_le_add le_rfl (hellinger (ha i) (hb i)))
    rcases le_total (a i) (b i) with h|h
    · rw [min_eq_left h,sub_self,mul_zero]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (ha _)) (sq_nonneg _)
    · rw [min_eq_right h]
      have h1 := sq_nonneg (δ * sqrt (a i) - (sqrt (a i) - sqrt (b i)))
      have h2 := mul_nonneg hd.le (sq_nonneg (sqrt (a i) - sqrt (b i)))
      rw [sub_sq, mul_pow,Real.sq_sqrt (ha i)] at h1
      have hh := mul_nonneg hd.le (sq_nonneg (sqrt (a i) - sqrt (b i)))
      rw [sub_sq,Real.sq_sqrt (ha i),Real.sq_sqrt (hb i).le] at hh
      nlinarith only [h1,hh,congrArg (· * δ) (Real.sq_sqrt (ha i))]
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,hma,hmb] at hh
  unfold Sparse.kl at hk
  apply le_of_mul_le_mul_left _ hd
  linarith

end Frag
