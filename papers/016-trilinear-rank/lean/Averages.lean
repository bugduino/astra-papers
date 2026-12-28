import Moment
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Probability and real-variable tools for the weighted generating function. -/
namespace ThreeSlices
noncomputable section
open Finset
variable {I : Type} [Fintype I] [Nonempty I]
def av (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I
theorem av_const (b : ℝ) : av (fun _ : I => b) = b := by
  simp [av, mul_div_cancel_left₀, Fintype.card_ne_zero]
theorem av_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)
theorem av_lt {f g : I → ℝ} (h : ∀ i, f i ≤ g i) {j : I} (hj : f j < g j) : av f < av g :=
  div_lt_div_of_pos_right (sum_lt_sum (fun i _ => h i) ⟨j,mem_univ _,hj⟩) (by positivity)
omit [Nonempty I] in
theorem av_mul (b : ℝ) (f : I → ℝ) : av (fun i => b*f i) = b * av f := by
  rw [av,av,← mul_sum, mul_div_assoc]
omit [Nonempty I] in
theorem av_add (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by
  rw [av,av,av,sum_add_distrib,add_div]
omit [Nonempty I] in
theorem av_div (f : I → ℝ) (b : ℝ) : av (fun i => f i / b) = av f / b := by
  rw [av,av,← sum_div,div_right_comm]
omit [Nonempty I] in
theorem av_shift [AddCommGroup I] (f : I → ℝ) (a : I) :
    av (fun i => f (i+a)) = av f := by
  exact congrArg (· / (Fintype.card I:ℝ)) (Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl))
omit [Nonempty I] in
theorem av_product [AddCommGroup I] (f : I → ℝ) :
    av (fun a => av (fun i => f i * f (i+a))) = av f ^ 2 := by
  unfold av
  simp only [← sum_div]
  rw [sum_comm]
  have e (i : I) : ∑ a : I, f (i+a) = ∑ a, f a :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
  simp_rw [← mul_sum, e, ← sum_mul]
  ring

theorem av_holder {f g : I → ℝ} {a b p q : ℝ} (hpq : p.HolderConjugate q)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (ha : 0 < a) (hb : 0 < b)
    (hf' : av (fun i => f i ^ p) ≤ a ^ p)
    (hg' : av (fun i => g i ^ q) ≤ b ^ q) :
    av (fun i => f i * g i) ≤ a*b := by
  have aux {r c : ℝ} (hc : 0 < c) (hr : 0 < r) (u : I → ℝ) (hu : ∀ i, 0 ≤ u i)
      (hs : av (fun i => u i ^ r) ≤ c^r) :
      av (fun i => (u i/c)^r / r) ≤ r⁻¹ := by
    simp_rw [Real.div_rpow (hu _) hc.le]
    rw [av_div, av_div, ← one_div]
    exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hs) hr.le
  have h := av_le (fun i => Real.young_inequality_of_nonneg
    (div_nonneg (hf i) ha.le) (div_nonneg (hg i) hb.le) hpq)
  simp_rw [div_mul_div_comm] at h
  rw [av_div, av_add] at h
  exact (div_le_one (mul_pos ha hb)).mp (h.trans ((add_le_add
    (aux ha hpq.pos f hf hf') (aux hb hpq.symm.pos g hg hg')).trans_eq hpq.inv_add_inv_eq_one))

def hh (x : ℝ) := (1+x)/2
theorem hh_pos {x : ℝ} (h : 0 ≤ x) : 0 < hh x := by unfold hh; positivity
theorem hh_le {x : ℝ} (h : x ≤ 1) : hh x ≤ 1 := by unfold hh; linarith

/- The normalized moment is bounded. An approximate supremum suffices;
   this argument never needs continuity at the zero endpoint. -/
theorem squeeze_moment (G : ℝ → ℝ) (s p : ℝ) (hp : 0 ≤ p)
    (bound : ∀ x, 0 < x → x ≤ 1 → G x ≤ 1)
    (one : G 1 = 1) (lim : ∀ y, 0 ≤ y → y ≤ 1 → p ≤ hh y ^ s)
    (recurr : ∀ x, 0 < x → x ≤ 1 →
      G x ^ 2 ≤ hh (x^2) ^ s * G (x/hh (x^2)) + p*(G (x^2) - hh (x^2)^s))
    (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) : G x ≤ hh x ^ s := by
  let D := fun z : ℝ => G z / hh z ^ s
  let E := D '' Set.Ioc 0 1
  have top : BddAbove E := by
    refine ⟨1 / (min 1 (hh 0 ^ s)), ?_⟩
    rintro _ ⟨z,⟨hz,hz1⟩,rfl⟩
    have low : 0 < min 1 (hh 0 ^ s) := lt_min one_pos (Real.rpow_pos_of_pos (hh_pos le_rfl) _)
    apply div_le_div₀ (show (0:ℝ) ≤ 1 by norm_num) (bound z hz hz1) low _
    rcases le_total 0 s with h|h
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow (hh_pos le_rfl).le
        (by unfold hh; linarith) h)
    · apply (min_le_left _ _).trans
      simpa using Real.rpow_le_rpow_of_exponent_ge (hh_pos hz.le) (hh_le hz1) h
  let M := sSup E
  have ub (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) : G z ≤ hh z ^ s * M := by
    rw [mul_comm]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (hh_pos hz.le) _)).mp
      (le_csSup top (show D z ∈ E from ⟨z,⟨hz,hz1⟩,rfl⟩))
  have hm : 1 ≤ M := by simpa [one,show hh 1 = 1 by norm_num [hh]] using ub 1 one_pos le_rfl
  have hsq : M ≤ Real.sqrt (2*M-1) := by
    apply csSup_le
    · exact ⟨D 1,1,⟨one_pos,le_rfl⟩,rfl⟩
    rintro _ ⟨z,⟨hz,hz1⟩,rfl⟩
    have hz2 : z^2 ≤ 1 := by nlinarith
    obtain ⟨ht,hy,hy1,hid⟩ := transform z hz.le
    let t := hh (z^2)
    let y := z/t
    change 0 < t at ht
    change 0 ≤ y at hy
    change y ≤ 1 at hy1
    change t * hh y = hh z ^ 2 at hid
    have hc := Real.rpow_pos_of_pos ht s
    have hd := Real.rpow_pos_of_pos (hh_pos hy) s
    have he : (hh z ^ s)^2 = t ^ s * hh y ^ s := by
      rw [← Real.mul_rpow ht.le (hh_pos hy).le,hid,← Real.rpow_natCast_mul (hh_pos hz.le).le,
        ← Real.rpow_mul_natCast (hh_pos hz.le).le,mul_comm]
    have h := (recurr z hz hz1).trans (add_le_add
      (mul_le_mul_of_nonneg_left (ub y (div_pos hz ht) hy1) hc.le)
      (le_refl _))
    apply Real.le_sqrt_of_sq_le
    dsimp only [D]
    rw [div_pow,div_le_iff₀ (by have := hh_pos hz.le; positivity),he]
    have pp := mul_le_mul_of_nonneg_right (lim y hy hy1)
      (mul_nonneg hc.le (sub_nonneg.mpr hm))
    have uu := mul_le_mul_of_nonneg_left (ub (z^2) (by positivity) hz2) hp
    change p * _ ≤ p * (t^s*M) at uu
    change _ ≤ t^s * (hh y ^ s * M) + p * (G (z^2) - t^s) at h
    linarith only [h,pp,uu]
  have hM : M ≤ 1 := by
    have hh2 := Real.sq_sqrt (show 0 ≤ 2*M-1 by linarith)
    nlinarith [sq_nonneg (M-1)]
  exact (ub x hx hx1).trans (mul_le_of_le_one_right (Real.rpow_pos_of_pos (hh_pos hx.le) s).le hM)
end
end ThreeSlices
