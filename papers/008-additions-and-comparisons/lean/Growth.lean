import Projection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Astra
noncomputable section
open Classical Finset Submodule Real
variable {I : Type} [Fintype I] {f g a b : Fn I} {S T : Reg I}

/-- The error bound may depend on the ray, but is independent of its length. -/
def Rate (f a : Fn I) : Prop :=
  ∀ x, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |f (t • x) - t * a x| ≤ C

def close (f g : Fn I) (C : ℝ) : Prop := ∀ x, |f x - g x| ≤ C

lemma Rate.change {C : ℝ} (h : Rate f a) (hc : close g f C) : Rate g a := by
  intro x
  obtain ⟨B,hB⟩ := h x
  exact ⟨C+B,fun t ht =>
    (abs_sub_le _ (f (t • x)) _).trans (add_le_add (hc _) (hB t ht))⟩

lemma Rate.add (h : Rate f a) (k : Rate g b) : Rate (f+g) (a+b) := by
  intro x
  obtain ⟨A,hA⟩ := h x
  obtain ⟨B,hB⟩ := k x
  refine ⟨A+B,fun t ht => ?_⟩
  simp only [Pi.add_apply,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hA t ht) (hB t ht))

lemma Rate.scale (h : Rate f a) (r : ℝ) : Rate (r • f) (r • a) := by
  intro x
  obtain ⟨A,hA⟩ := h x
  refine ⟨|r| * A,fun t ht => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm t r,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hA t ht) (abs_nonneg _)

lemma Rate.sub (h : Rate f a) (k : Rate g b) : Rate (f-g) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

def high (f g : Fn I) : Fn I := fun x => max (f x) (g x)

lemma Rate.highest (h : Rate f a) (k : Rate g b) : Rate (high f g) (high a b) := by
  intro x
  obtain ⟨A,hA⟩ := h x
  obtain ⟨B,hB⟩ := k x
  refine ⟨max A B,fun t ht => ?_⟩
  simp only [high,mul_max_of_nonneg _ _ ht]
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le_max (hA t ht) (hB t ht))

lemma Rate.const (c : ℝ) : Rate (fun _ : V I => c) 0 :=
  fun _ => ⟨|c|,fun t _ => by simp⟩

lemma Rate.var (i : I) : Rate (fun x : V I => x i) (form (axis i 1)) := by
  intro x
  exact ⟨0,fun _ _ => by simp [form,axis,ite_mul]⟩

lemma slope_le {u v C : ℝ} (h : ∀ t : ℝ, 0 ≤ t → t*u ≤ t*v + C) : u ≤ v := by
  by_contra! hlt
  have hp := sub_pos.mpr hlt
  have hn := h ((|C|+1)/(u-v))
    (div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) hp.le)
  have he := div_mul_cancel₀ (|C|+1) hp.ne'
  linarith [le_abs_self C]

lemma Rate.support {E : Finset (V I)} (h : Rate f a) (hs : Supports E f) :
    Supports E a := by
  intro x
  obtain ⟨w,hw,hv⟩ := (hs x).2
  obtain ⟨C,hC⟩ := h x
  have eq : a x = f x := by
    have line : ∀ t : ℝ, 0 ≤ t → f (t • x) = t * f x := by
      intro t ht
      obtain ⟨hmax,y,hy,he⟩ := hs (t • x)
      have lo := hmax w hw
      rw [form_smul,hv] at lo
      rw [form_smul] at he
      exact le_antisymm (he ▸ mul_le_mul_of_nonneg_left ((hs x).1 _ hy) ht) lo
    apply le_antisymm
    · apply slope_le (C:=C)
      intro t ht
      have hh := abs_le.mp (hC t ht)
      rw [line t ht] at hh
      linarith
    · apply slope_le (C:=C)
      intro t ht
      have hh := abs_le.mp (hC t ht)
      rw [line t ht] at hh
      linarith
  rw [eq]
  exact hs x

def Known (S : Reg I) (f : Fn I) := ∃ a, Ready ⊤ S a ∧ Rate f a

lemma Known.const (S : Reg I) (c : ℝ) : Known S (fun _ => c) :=
  ⟨0,Ready.reg _ S.zero_mem,Rate.const _⟩

lemma Known.var (S : Reg I) (i : I) : Known S (fun x => x i) :=
  ⟨_,Ready.linear mem_top S,Rate.var i⟩

lemma Known.add (h : Known S f) (k : Known S g) : Known S (f+g) := by
  obtain ⟨_,ha,hr⟩ := h
  obtain ⟨_,hb,ht⟩ := k
  exact ⟨_,ha.add hb,hr.add ht⟩

lemma Known.scale (h : Known S f) (c : ℝ) : Known S (c • f) := by
  obtain ⟨_,ha,hr⟩ := h
  exact ⟨_,ha.scale _,hr.scale _⟩

lemma Known.sub (h : Known S f) (k : Known S g) : Known S (f-g) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

lemma Known.change {C : ℝ} (h : Known S f) (hc : close g f C) : Known S g := by
  obtain ⟨_,ha,hr⟩ := h
  exact ⟨_,ha,hr.change hc⟩

lemma Known.incl (h : Known S f) (hst : S ≤ T) : Known T f := by
  obtain ⟨_,ha,hr⟩ := h
  exact ⟨_,ha.incl hst,hr⟩

lemma Known.highest (h : Known S f) (k : Known S g) :
    ∃ u, Ready ⊤ S u ∧ Known (store S u) (high f g) := by
  obtain ⟨a,ha,hr⟩ := h
  obtain ⟨b,hb,ht⟩ := k
  have hrdy : Ready ⊤ S (a-b) := by simpa [sub_eq_add_neg] using ha.add (hb.scale (-1))
  refine ⟨a-b,hrdy,_,?_,hr.highest ht⟩
  have hmem : rect (a-b) ∈ store S (a-b) := mem_sup_right (subset_span (Set.mem_singleton _))
  have eq : high a b = rect (a-b) + b := by
    ext x
    simp only [high,Pi.add_apply,rect,Pi.sub_apply]
    by_cases h : a x ≤ b x
    · rw [max_eq_right h,max_eq_left (sub_nonpos.mpr h),zero_add]
    · rw [max_eq_left (le_of_not_ge h),max_eq_right (sub_nonneg.mpr (le_of_not_ge h)),sub_add_cancel]
  rw [eq]
  exact (Ready.reg _ hmem).add (hb.incl le_sup_left)

end
end Astra
