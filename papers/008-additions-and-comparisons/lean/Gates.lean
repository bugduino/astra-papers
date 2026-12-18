import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
Shared homogeneous circuits in chronological order. Each preactivation
uses any signed linear form and any linear combination of all earlier
rectifiers. The register space grows by one generator, even if the
generator is reused. A list records gates, including repetitions.
-/
namespace Astra
noncomputable section
open Classical Finset Submodule
abbrev V (I : Type) := I → ℝ
abbrev Fn (I : Type) := V I → ℝ
abbrev Reg (I : Type) := Submodule ℝ (Fn I)
abbrev Space (I : Type) := Submodule ℝ (V I)
variable {I : Type} [Fintype I]

def form (a : V I) : Fn I := fun x => ∑ i, a i * x i

theorem form_add (a x y : V I) : form a (x+y) = form a x + form a y := by
  simp [form, mul_add, sum_add_distrib]

theorem form_smul (a x : V I) (t : ℝ) : form a (t • x) = t * form a x := by
  simp [form, mul_sum, mul_left_comm]

def rect (u : Fn I) : Fn I := fun x => max 0 (u x)
def store (S : Reg I) (u : Fn I) : Reg I := S ⊔ span ℝ {rect u}
def Ready (U : Space I) (S : Reg I) (f : Fn I) : Prop :=
  ∃ w ∈ U, ∃ h ∈ S, f = form w + h

inductive Run (U : Space I) : Reg I → List (Fn I) → Reg I → Prop
  | nil (S) : Run U S [] S
  | step {S u l Z} : Ready U S u → Run U (store S u) l Z → Run U S (u :: l) Z

def Network (l : List (Fn I)) (f : Fn I) : Prop :=
  ∃ Z, Run ⊤ ⊥ l Z ∧ Ready ⊤ Z f

variable {U : Space I} {S T Z : Reg I} {u f a b : Fn I} {l k : List (Fn I)}
lemma Run.cut (h : Run U S (l ++ k) T) :
    ∃ Z, Run U S l Z ∧ Run U Z k T := by
  induction l generalizing S with
  | nil => exact ⟨S, .nil _, h⟩
  | cons u l ih =>
    cases h with
    | step hu hr =>
      obtain ⟨Z,hZ,hk⟩ := ih hr
      exact ⟨Z,.step hu hZ,hk⟩

lemma Run.join (h : Run U S l T) (hk : Run U T k Z) : Run U S (l ++ k) Z := by
  induction h with
  | nil => exact hk
  | step hu _ ih => exact .step hu (ih hk)

lemma Run.enlarge (h : Run U S l T) : Run ⊤ S l T := by
  induction h with
  | nil => exact .nil _
  | step hu _ ih =>
    obtain ⟨w,_,v,hv,rfl⟩ := hu
    exact .step ⟨w,mem_top,v,hv,rfl⟩ ih

/-- Exact last linear piece along a ray, with a threshold depending on x. -/
def Ray (d : V I) (f a : Fn I) : Prop :=
  ∀ x, ∃ R : ℝ, ∀ t ≥ R, f (t • d + x) = t * f d + a x

variable {d : V I}

lemma Ray.zero (d : V I) : Ray d 0 0 := by
  intro x
  exact ⟨0,fun _ _ => by simp⟩

lemma Ray.linear (d w : V I) : Ray d (form w) (form w) := by
  intro x
  exact ⟨0,fun _ _ => by rw [form_add, form_smul]⟩

lemma Ray.add (ha : Ray d f a) (hb : Ray d u b) : Ray d (f+u) (a+b) := by
  intro x
  obtain ⟨r, hr⟩ := ha x
  obtain ⟨s, hs⟩ := hb x
  refine ⟨max r s,fun t ht => ?_⟩
  simp only [Pi.add_apply, hr t (le_of_max_le_left ht), hs t (le_of_max_le_right ht)]
  ring

lemma Ray.scale (ha : Ray d f a) (c : ℝ) : Ray d (c • f) (c • a) := by
  intro x
  obtain ⟨r, hr⟩ := ha x
  refine ⟨r,fun t ht => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hr t ht]
  ring

lemma Ray.pos (ha : Ray d u a) (h : 0 < u d) : Ray d (rect u) a := by
  intro x
  obtain ⟨r, hr⟩ := ha x
  refine ⟨max r (-a x / u d),fun t ht => ?_⟩
  have hh := (div_le_iff₀ h).mp (le_of_max_le_right ht)
  simp only [rect,hr t (le_of_max_le_left ht),max_eq_right h.le,
    max_eq_right (show 0 ≤ t * u d + a x by linarith)]

lemma Ray.neg (ha : Ray d u a) (h : u d < 0) : Ray d (rect u) 0 := by
  intro x
  obtain ⟨r, hr⟩ := ha x
  refine ⟨max r (a x / -u d),fun t ht => ?_⟩
  have hh := (div_le_iff₀ (neg_pos.mpr h)).mp (le_of_max_le_right ht)
  simp [rect,hr t (le_of_max_le_left ht),max_eq_left h.le,
    max_eq_left (show t * u d + a x ≤ 0 by linarith)]

lemma Ray.tie (ha : Ray d u a) (h : u d = 0) : Ray d (rect u) (rect a) := by
  intro x
  obtain ⟨r, hr⟩ := ha x
  exact ⟨r,fun t ht => by simp [rect,hr t ht,h]⟩

def Carries (U : Space I) (d : V I) (S T : Reg I) : Prop :=
  ∀ f ∈ S, ∃ a, Ready U T a ∧ Ray d f a

lemma Ready.incl (ha : Ready U S a) (hst : S ≤ T) : Ready U T a := by
  obtain ⟨w, hw, h, hh, rfl⟩ := ha
  exact ⟨w,hw,h,hst hh,rfl⟩

lemma Ready.weaken (ha : Ready U S a) : Ready ⊤ S a := by
  obtain ⟨w, _, h, hh, rfl⟩ := ha
  exact ⟨w,mem_top,h,hh,rfl⟩

lemma Ready.reg (U : Space I) (hh : a ∈ S) : Ready U S a :=
  ⟨0,U.zero_mem,a,hh,by ext x; simp [form]⟩

lemma Ready.linear (hw : a' ∈ U) (S : Reg I) : Ready U S (form a') :=
  ⟨a',hw,0,S.zero_mem,by simp⟩

lemma Ready.add (ha : Ready U S a) (hb : Ready U S b) : Ready U S (a+b) := by
  obtain ⟨w, hw, h, hh, rfl⟩ := ha
  obtain ⟨v, hv, g, hg, rfl⟩ := hb
  refine ⟨w+v,U.add_mem hw hv,h+g,S.add_mem hh hg,?_⟩
  ext x
  simp only [Pi.add_apply, form, add_mul, sum_add_distrib]
  ring

lemma Ready.scale (ha : Ready U S a) (c : ℝ) : Ready U S (c • a) := by
  obtain ⟨w, hw, h, hh, rfl⟩ := ha
  refine ⟨c • w,U.smul_mem c hw,c • h,S.smul_mem c hh,?_⟩
  ext x
  simp [form,mul_add,mul_sum,mul_assoc]

lemma Carries.empty (U : Space I) (d : V I) : Carries U d ⊥ ⊥ := by
  intro f hf
  rw [mem_bot] at hf
  subst f
  exact ⟨0,Ready.reg U (zero_mem _), Ray.zero d⟩

lemma Carries.read (hc : Carries U d S T) (hf : Ready U S f) :
    ∃ a, Ready U T a ∧ Ray d f a := by
  obtain ⟨w,hw,h,hh,rfl⟩ := hf
  obtain ⟨v,hv,hr⟩ := hc h hh
  exact ⟨_,(Ready.linear hw T).add hv, (Ray.linear d w).add hr⟩

lemma Carries.extend (hc : Carries U d S T) (ht : T ≤ Z)
    (ha : Ready U Z a) (hr : Ray d (rect u) a) : Carries U d (store S u) Z := by
  intro f hf
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hf
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  obtain ⟨v,hv,hv'⟩ := hc _ hx
  exact ⟨_,(hv.incl ht).add (ha.scale c),hv'.add (hr.scale c)⟩

lemma Carries.weaken (hc : Carries U d S T) : Carries ⊤ d S T := by
  intro f hf
  obtain ⟨v,hv,hr⟩ := hc _ hf
  exact ⟨v,hv.weaken,hr⟩

def hits (l : List (Fn I)) (d : V I) := l.countP (fun u => decide (u d ≠ 0))

@[simp] theorem hits_cons (u : Fn I) (l : List (Fn I)) (d : V I) :
    hits (u::l) d = hits l d + if u d ≠ 0 then 1 else 0 := by
  simp [hits,List.countP_cons]

@[simp] theorem hits_append (l k : List (Fn I)) (d : V I) :
    hits (l++k) d = hits l d + hits k d := List.countP_append

lemma Run.push (h : Run U S l Z) (hc : Carries U d S T) :
    ∃ k Y, Run U T k Y ∧ Carries U d Z Y ∧ k.length + hits l d = l.length := by
  induction h generalizing T with
  | nil => exact ⟨[],T,.nil _,hc,rfl⟩
  | @step S u l Z hu _ ih =>
    obtain ⟨a,ha,hr⟩ := hc.read hu
    rcases lt_trichotomy (u d) 0 with hn|hz|hp
    · obtain ⟨k,Y,hk,hy,hc'⟩ := ih (hc.extend le_rfl (Ready.reg U (zero_mem T)) (hr.neg hn))
      exact ⟨k,Y,hk,hy,by simp [hn.ne]; omega⟩
    · have hmem : rect a ∈ store T a := mem_sup_right (subset_span (Set.mem_singleton _))
      obtain ⟨k,Y,hk,hy,hc'⟩ := ih (hc.extend (show T ≤ store T a from le_sup_left)
        (Ready.reg U hmem) (hr.tie hz))
      exact ⟨a::k,Y,.step ha hk,hy,by simp [hz]; omega⟩
    · obtain ⟨k,Y,hk,hy,hc'⟩ := ih (hc.extend le_rfl ha (hr.pos hp))
      exact ⟨k,Y,hk,hy,by simp [hp.ne']; omega⟩

end
end Astra
