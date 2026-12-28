import FragHolder
import SparseThin

/-! Relative entropy contraction for an independently thinned sample
whose density is at most C relative to a product law. -/
noncomputable section
namespace Frag
open Finset
open Real (log exp)
variable {V : Type} [Fintype V] [DecidableEq V] {t p C : ℝ} {μ : Finset V → ℝ}

def thinned (t : ℝ) (μ : Finset V → ℝ) :=
  push (fun a : Finset V × Finset V => μ a.1 * ber t a.2) (fun a => a.1 ∩ a.2)

lemma thinned_nn (ht : 0 < t) (ht1 : t ≤ 1) (hm : ∀ i, 0 ≤ μ i) (U : Finset V) :
    0 ≤ thinned t μ U := push_nn (fun _ => mul_nonneg (hm _) (ber_nn ht.le ht1 _)) _ _

lemma thinned_mass (t : ℝ) (hm : ∑ i, μ i = 1) : ∑ U, thinned t μ U = 1 := by
  unfold thinned
  rw [push_mass,Fintype.sum_prod_type]
  simp [← mul_sum,ber_sum,hm]

lemma thinned_test (μ : Finset V → ℝ) (t : ℝ) (F : Finset V → ℝ) :
    (∑ U, thinned t μ U * F U) = ∑ W, μ W * ∑ T, ber t T * F (W ∩ T) := by
  unfold thinned
  rw [push_sum,Fintype.sum_prod_type]
  simp only [mul_assoc,mul_sum]

omit [DecidableEq V] in
lemma log_gmean (ht : 0 < t) (F : Finset V → ℝ) :
    t * log (gmean t F) = ∑ T, ber t T * log (F T) := by
  rw [gmean,Real.log_exp,mul_sum]
  exact sum_congr rfl fun T _ => by rw [← mul_assoc,mul_div_cancel₀ _ ht.ne']

lemma log_shrink (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (hc : 0 < C) (hn : ∀ W, 0 ≤ μ W) (hm : ∑ W, μ W = 1)
    (hd : ∀ W, μ W ≤ C * ber p W) (F : Finset V → ℝ) (hf : ∀ i, 0 < F i) :
    (∑ U, thinned t μ U * log (F U)) ≤ log (∑ U, ber (p*t) U * F U) + t * log C := by
  let G (W : Finset V) := gmean t (fun T => F (W ∩ T))
  let H (T : Finset V) := ∑ W, ber p W * F (W ∩ T)
  have hg (W : Finset V) : 0 < G W := Real.exp_pos _
  have hh (T : Finset V) : 0 < H T := by
    obtain ⟨W,hw⟩ := pos_sum (show 0 < ∑ W : Finset V, ber p W by rw [ber_sum];norm_num)
    exact lt_of_lt_of_le (mul_pos hw (hf _)) (single_le_sum
      (f := fun W => ber p W * F (W ∩ T)) (fun _ _ => mul_nonneg
        (ber_nn hp.le hp1 _) (hf _).le) (mem_univ W))
  have hs : 0 < ∑ W, μ W * G W := by
    obtain ⟨W,hw⟩ := pos_sum (show 0 < ∑ W, μ W by rw [hm];norm_num)
    exact lt_of_lt_of_le (mul_pos hw (hg _))
      (single_le_sum (f := fun W => μ W * G W)
        (fun _ _ => mul_nonneg (hn _) (hg _).le) (mem_univ W))
  have ha : (∑ W, μ W * G W) ≤ C * gmean t H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (gm_full ht ht1 hp hp1 F hf) hc.le)
    rw [mul_sum]
    exact sum_le_sum fun W _ => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hd W) (hg W).le
  have hb : (∑ T, ber t T * H T) = ∑ U, ber (p*t) U * F U := by
    unfold H
    simp only [mul_sum]
    rw [sum_comm]
    have he := thinned_test (ber p) t F
    unfold thinned at he
    rw [meet_ber hp ht] at he
    rw [he]
    simp only [mul_sum]
    exact sum_congr rfl fun W _ => sum_congr rfl fun T _ => by ring
  calc
    _ = t * ∑ W, μ W * log (G W) := by
      rw [thinned_test μ t (fun U => log (F U)),mul_sum _ _ t]
      exact sum_congr rfl fun W _ => by rw [mul_left_comm t,log_gmean ht]
    _ ≤ t * log (C * gmean t H) := mul_le_mul_of_nonneg_left
      ((jensen_log hn hm hg).trans (Real.log_le_log hs ha)) ht.le
    _ ≤ _ := by
      rw [Real.log_mul hc.ne' (show 0 < gmean t H from Real.exp_pos _).ne',mul_add,log_gmean ht,add_comm]
      exact add_le_add ((jensen_log (ber_nn ht.le ht1) (ber_sum t V) hh).trans (by rw [hb])) le_rfl

theorem shrink (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p) (hp1 : p < 1)
    (hc : 0 < C) (hn : ∀ W, 0 ≤ μ W) (hm : ∑ W, μ W = 1)
    (hd : ∀ W, μ W ≤ C * ber p W) :
    Sparse.kl (thinned t μ) (ber (p*t)) ≤ t * log C := by
  let Q := Sparse.Law.ofMass (thinned t μ) (thinned_nn ht ht1 hn) (thinned_mass _ hm)
  have he : Q.mass = thinned t μ := by
    funext U
    have hh : Q.mass U = (∑ W, thinned t μ W * (if W = U then 1 else 0)) := by
      unfold Sparse.Law.mass Sparse.Law.prob Q Sparse.Law.ofMass
      dsimp
      exact sum_congr rfl fun W _ => by by_cases h : W = U <;> simp [h]
    rw [hh]; simp [mul_ite]
  rw [← he]
  exact Sparse.kl_test Q _ (Sparse.ber_pos (mul_pos hp ht)
    ((mul_le_of_le_one_right hp.le ht1).trans_lt hp1)) (ber_sum _ _) (fun F hf =>
    log_shrink ht ht1 hp hp1.le hc hn hm hd F hf)

end Frag
