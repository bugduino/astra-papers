import FragReveal
import FragProjection

/-! A finite weighted Hölder inequality for independent coordinates.
Each factor uses only its retained coordinates. This proves relative
entropy contraction under independent thinning without an entropy library. -/
noncomputable section
namespace Frag
open Finset
open Real (log exp)
open Sparse (ref)
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] {t p : ℝ}

lemma jensen_log {m : X → ℝ} (hm : ∀ i, 0 ≤ m i) (hs : ∑ i, m i = 1)
    {f : X → ℝ} (hf : ∀ i, 0 < f i) :
    (∑ i, m i * log (f i)) ≤ log (∑ i, m i * f i) := by
  let c := ∑ i, m i * f i
  have hc : 0 < c := by
    obtain ⟨i,hi⟩ := pos_sum (show 0 < ∑ i, m i by rw [hs]; norm_num)
    exact lt_of_lt_of_le (mul_pos hi (hf i)) (single_le_sum (f := fun i => m i * f i)
      (fun i _ => mul_nonneg (hm i) (hf i).le) (mem_univ i))
  have h (i : X) : m i * (log (f i) - log c) ≤ m i * (f i/c-1) := by
    rw [← Real.log_div (hf i).ne' hc.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hf i) hc)) (hm i)
  have he := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [mul_sub,mul_one,sum_sub_distrib,← sum_mul,← mul_div_assoc,← sum_div,hs,one_mul] at he
  change _ - log c ≤ c/c-1 at he
  rw [div_self hc.ne',sub_self] at he
  exact sub_nonpos.mp he

def gmean (t : ℝ) (F : Finset V → ℝ) := exp (∑ T, ber t T / t * log (F T))

lemma gm_ratio (ht : 0 < t) (ht1 : t ≤ 1) (v : V)
    {F G : Finset V → ℝ} (hf : ∀ T, 0 < F T) (hg : ∀ T, 0 < G T)
    (he : ∀ T, v ∉ T → F T = G T) :
    gmean t F / gmean t G ≤ ∑ T, (if v ∈ T then ber t T / t else 0) * (F T/G T) := by
  let m (T : Finset V) := if v ∈ T then ber t T / t else 0
  have hm (T : Finset V) : 0 ≤ m T := by
    unfold m
    split
    · exact div_nonneg (ber_nn ht.le ht1 _) ht.le
    · exact le_rfl
  have hs : ∑ T, m T = 1 := by
    have hh := contains ht ({v} : Finset V)
    simp only [singleton_subset_iff,card_singleton,pow_one] at hh
    simpa [m,sum_div,ite_div] using (congrArg (· / t) hh).trans (div_self ht.ne')
  have hh := jensen_log hm hs (f := fun T => F T/G T) (fun T => div_pos (hf _) (hg _))
  have hj : 0 < ∑ T, m T * (F T/G T) := by
    obtain ⟨T,ht'⟩ := pos_sum (show 0 < ∑ T, m T by rw [hs]; norm_num)
    exact lt_of_lt_of_le (mul_pos ht' (div_pos (hf _) (hg _)))
      (single_le_sum (f := fun T => m T * (F T/G T))
        (fun T _ => mul_nonneg (hm T) (div_pos (hf _) (hg _)).le) (mem_univ T))
  unfold gmean
  rw [← Real.exp_sub,← sum_sub_distrib]
  refine (Real.exp_le_exp.mpr (le_trans (le_of_eq ?_) hh)).trans (Real.exp_log hj).le
  refine sum_congr rfl fun T _ => ?_
  by_cases hv : v ∈ T
  · rw [Real.log_div (hf _).ne' (hg _).ne']
    simp [m,hv,mul_sub]
  · simp [he T hv,m,hv]

lemma gm_mix (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) (v : V)
    {F G : Finset V → ℝ} (hf : ∀ T, 0 < F T) (hg : ∀ T, 0 < G T)
    (he : ∀ T, v ∉ T → F T = G T) :
    (1-p)*gmean t F + p*gmean t G ≤ gmean t (fun T => (1-p)*F T + p*G T) := by
  let H (T : Finset V) := (1-p)*F T + p*G T
  have hH (T : Finset V) : 0 < H T :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp1) (hf _).le) (mul_pos hp (hg _))
  have h1 (T : Finset V) (hv : v ∉ T) : F T = H T := by unfold H; rw [he T hv]; ring
  have h2 (T : Finset V) (hv : v ∉ T) : G T = H T := (he T hv).symm.trans (h1 T hv)
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left (gm_ratio ht ht1 v hf hH h1) (sub_nonneg.mpr hp1))
    (mul_le_mul_of_nonneg_left (gm_ratio ht ht1 v hg hH h2) hp.le)
  rw [← mul_div_assoc, ← mul_div_assoc,← add_div,mul_sum,mul_sum,← sum_add_distrib] at hh
  apply (div_le_one (show 0 < gmean t H from Real.exp_pos _)).mp
  refine hh.trans ?_
  have hsum : (∑ T : Finset V, if v ∈ T then ber t T / t else 0) = 1 := by
    have ha := contains ht ({v} : Finset V)
    simp only [singleton_subset_iff,card_singleton,pow_one] at ha
    simpa [sum_div,ite_div] using (congrArg (· / t) ha).trans (div_self ht.ne')
  refine le_trans (sum_le_sum fun T _ => ?_) hsum.le
  let m := if v ∈ T then ber t T / t else 0
  change (1-p)*(m*(F T/H T)) + p*(m*(G T/H T)) ≤ m
  rw [mul_left_comm _ m,mul_left_comm p m,← mul_add,← mul_div_assoc,← mul_div_assoc,
      ← add_div,show (1-p)*F T+p*G T=H T by rfl,div_self (hH _).ne',mul_one]


lemma gm_ref (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (D : Finset V) (G : Finset V → Finset V → ℝ) (hg : ∀ W T, 0 < G W T)
    (he : ∀ W T i, i ∉ T → G W T = G (insert i W) T) :
    ref p D (fun W => gmean t (G W)) ≤ gmean t (fun T => ref p D (fun W => G W T)) := by
  induction D using Finset.induction_on generalizing G with
  | empty => simp [ref,← sum_mul,ber_sum]
  | @insert v D hv ih =>
    let H (W T : Finset V) := (1-p)*G W T+p*G (insert v W) T
    have hh (W T : Finset V) : 0 < H W T := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hp1) (hg _ _).le) (mul_pos hp (hg _ _))
    have hhe (W T : Finset V) (i : V) (hi : i ∉ T) : H W T = H (insert i W) T := by
      unfold H
      rw [← he W T i hi,insert_comm,← he (insert v W) T i hi]
    simp_rw [Sparse.ref_insert p hp D v hv]
    refine le_trans ?_ (ih H hh hhe)
    refine ref_mono hp.le hp1 ?_
    intro W _
    dsimp only [Sparse.flip,H]
    exact gm_mix (F := G W) (G := G (insert v W)) ht ht1 hp hp1 v (hg W)
      (hg (insert v W)) (fun T h => he W T v h)

lemma gm_full (ht : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (F : Finset V → ℝ) (hf : ∀ W, 0 < F W) :
    (∑ W, ber p W * gmean t (fun T => F (W ∩ T))) ≤
      gmean t (fun T => ∑ W, ber p W * F (W ∩ T)) := by
  have he (W T : Finset V) (i : V) (hi : i ∉ T) : F (W ∩ T) = F (insert i W ∩ T) := by
    congr 1
    ext x
    by_cases h : x = i <;> simp [h,hi]
  simpa only [ref,inter_univ] using gm_ref ht ht1 hp hp1 univ (fun W T => F (W ∩ T))
    (fun W T => hf _) he

end Frag
