import Coupled
import Near

namespace Astra.Share
noncomputable section
open Classical Finset Real
variable {I : Type} [Fintype I] {F : Finset (V I)} {f a h : Fn I} {μ : ℝ}

lemma top_stable (hs : Supports F h) : Stable h := by
  intro C
  obtain ⟨B,hB⟩ := uniform F (fun a B => (∑ i, |a i|) * C ≤ B)
    (fun _ _ _ hab ha => ha.trans hab) (fun _ _ => ⟨_,le_rfl⟩)
  refine ⟨B,fun x z hz => ?_⟩
  obtain ⟨hx,u,hu,hu'⟩ := hs x
  obtain ⟨hy,v,hv,hv'⟩ := hs (x+z)
  have bu := abs_le.mp ((form_small u hz).trans (hB _ hu))
  have bv := abs_le.mp ((form_small v hz).trans (hB _ hv))
  have hux := hy _ hu
  rw [form_add] at hux hv'
  exact abs_le.mpr ⟨by linarith,by linarith [hx _ hv]⟩

/-- All positive input vectors are covered by the exponential parametrization. -/
def Fits (F : Finset (V I)) (f : Fn I) (D : V I → Prop) :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ x, D x → partition F (zoom x) / K ≤ f (zoom x) ∧
    f (zoom x) ≤ K * partition F (zoom x)

def BoundedOn (a h : Fn I) (D : V I → Prop) :=
  ∃ B, ∀ x, D x → |a x - h x| ≤ B

theorem bounded_iff (hb : Binary F) (hs : Supports F h) (ht : Tracks f a) (D) :
    Fits F f D ↔ BoundedOn a h D := by
  obtain ⟨C,hC⟩ := ht.bounded
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hs.ne
  constructor
  · rintro ⟨K,hK,ok⟩
    have hp : 0 < K := zero_lt_one.trans_le hK
    refine ⟨C+max (log K) (log (K*F.card)),fun x hx => ?_⟩
    obtain ⟨hl,hu⟩ := sandwich hb hs x
    obtain ⟨hl',hu'⟩ := ok x hx
    have h₁ := log_le_log (div_pos (exp_pos _) hp)
      ((div_le_div_of_nonneg_right hl hp.le).trans hl')
    have h₂ := log_le_log (ht.pos x) (hu'.trans (mul_le_mul_of_nonneg_left hu hp.le))
    rw [log_div (exp_pos _).ne' hp.ne',log_exp] at h₁
    rw [← mul_assoc,log_mul (mul_pos hp hc).ne' (exp_pos _).ne',log_exp] at h₂
    have e := abs_le.mp (hC x)
    unfold logs at e
    exact abs_le.mpr ⟨by linarith [le_max_left (log K) (log (K*F.card))],
      by linarith [le_max_right (log K) (log (K*F.card))]⟩
  · rintro ⟨B,hB⟩
    let K := max 1 (max (exp (C+B)) (F.card * exp (C+B)))
    have ku : exp (C+B) ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have kl : (F.card:ℝ) * exp (C+B) ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
    have kp : 0 < K := (exp_pos _).trans_le ku
    refine ⟨K,le_max_left _ _,fun x hx => ?_⟩
    have e := abs_le.mp ((abs_sub_le (logs f x) (a x) (h x)).trans (add_le_add (hC x) (hB x hx)))
    unfold logs at e
    obtain ⟨hl,hu⟩ := sandwich hb hs x
    have h₁ := exp_le_exp.mpr (show h x ≤ log (f (zoom x)) + (C+B) by linarith)
    have h₂ := exp_le_exp.mpr (show log (f (zoom x)) ≤ C+B + h x by linarith)
    rw [exp_add,exp_log (ht.pos x)] at h₁
    rw [exp_log (ht.pos x),exp_add] at h₂
    constructor
    · rw [div_le_iff₀ kp]
      refine hu.trans ((mul_le_mul_of_nonneg_left h₁ hc.le).trans ?_)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left kl (ht.pos x).le
    · exact h₂.trans (mul_le_mul ku hl (exp_pos _).le kp.le)

lemma shift_bound (ht : Tracks f a) (hs : Supports F h) (C : ℝ) :
    ∃ B, ∀ x z, Small z C → |a x - h x| ≤ B + |a (x+z) - h (x+z)| := by
  obtain ⟨P,hP⟩ := ht.stable C
  obtain ⟨Q,hQ⟩ := top_stable hs C
  refine ⟨P+Q,fun x z hz => ?_⟩
  have ap := abs_le.mp (hP x z hz)
  have aq := abs_le.mp (hQ x z hz)
  have atie := le_abs_self (a (x+z) - h (x+z))
  have btie := neg_le_abs (a (x+z) - h (x+z))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem on_cap (hb : Binary F) (hs : Supports F h) (ht : Tracks f a) (hμ : 1 < μ)
    (level : Fits F f (fun x => mass F h x = μ)) :
    Fits F f (fun x => μ ≤ mass F h x) := by
  obtain ⟨U,_,hu⟩ := tilt hb hs hμ
  obtain ⟨B,hB⟩ := shift_bound ht hs U
  obtain ⟨M,hM⟩ := (bounded_iff hb hs ht _).mp level
  apply (bounded_iff hb hs ht _).mpr
  refine ⟨B+M,fun x hx => ?_⟩
  obtain ⟨z,hz,he⟩ := hu x hx
  exact (hB x z hz).trans (add_le_add le_rfl (hM _ he))

theorem on_ties (hb : Binary F) (hs : Supports F h) (ht : Tracks f a)
    (cap : Fits F f (fun x => μ ≤ mass F h x)) :
    ∀ x, Rich F h μ x → a x = h x := by
  obtain ⟨B,hB⟩ := (bounded_iff hb hs ht _).mp cap
  intro x hx
  have hline (t : ℝ) (p : 0 ≤ t) : |t*a x-t*h x| ≤ B := by
    rw [← ht.hom _ _ p,← top_scale hs x p]
    exact hB _ (rich_ray hb hs hx p)
  apply le_antisymm
  · exact slope_le (C:=B) (fun t p => by linarith [(abs_le.mp (hline t p)).2])
  · exact slope_le (C:=B) (fun t p => by linarith [(abs_le.mp (hline t p)).1])

theorem from_ties (hb : Binary F) (hs : Supports F h) (ht : Tracks f a)
    (ties : ∀ x, Rich F h μ x → a x = h x) :
    Fits F f (fun x => μ ≤ mass F h x) := by
  obtain ⟨C,hC⟩ := near_ties hb hs μ
  obtain ⟨B,hB⟩ := shift_bound ht hs C
  apply (bounded_iff hb hs ht _).mpr
  refine ⟨B,fun x hx => ?_⟩
  obtain ⟨z,hz,he⟩ := hC x hx
  have e := hB x (-z) (fun i => by simpa using hz i)
  simpa only [← sub_eq_add_neg,ties _ he,sub_self,abs_zero,add_zero] using e

/-- The factor on either domain is existential and need not agree. -/
theorem criterion (hb : Binary F) (hs : Supports F h) (hμ : 1 < μ)
    {A} (p : Program I A) (ho : (f,a) ∈ A) :
    (Fits F f (fun x => mass F h x = μ) ↔ ∀ x, Rich F h μ x → a x = h x) ∧
    (Fits F f (fun x => μ ≤ mass F h x) ↔ ∀ x, Rich F h μ x → a x = h x) := by
  have ht : Tracks f a := p.tracks _ ho
  have eq := Iff.intro (on_ties hb hs ht (μ:=μ)) (from_ties hb hs ht)
  refine ⟨⟨fun level => eq.mp (on_cap hb hs ht hμ level),?_⟩,eq⟩
  intro ties
  obtain ⟨K,hK,h⟩ := eq.mpr ties
  exact ⟨K,hK,fun x hx => h _ hx.ge⟩

end
end Astra.Share
