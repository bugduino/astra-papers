import Counting

namespace Astra
noncomputable section
open Classical Finset Submodule
variable {I J : Type} [Fintype I] [Fintype J]

/-- Extension of an objective by zero on unobserved coordinates. -/
def extend (p : I → J) (x : V I) : V J :=
  fun j => ∑ i, if p i = j then x i else 0

lemma form_extend (p : I → J) (w : V J) :
    form w ∘ extend p = form (w ∘ p) := by
  ext x
  simp only [Function.comp_apply,form,extend,mul_sum]
  rw [sum_comm]
  simp [mul_ite]

def Pull (p : I → J) (S : Reg J) (T : Reg I) : Prop :=
  ∀ f ∈ S, f ∘ extend p ∈ T

variable {p : I → J} {S Y : Reg J} {T : Reg I}
  {l : List (Fn J)} {f : Fn J}

lemma Pull.read (h : Pull p S T) (hr : Ready ⊤ S f) : Ready ⊤ T (f ∘ extend p) := by
  obtain ⟨w,_,v,hv,rfl⟩ := hr
  refine ⟨w ∘ p, mem_top,_,h _ hv,?_⟩
  rw [← form_extend]
  rfl

lemma Pull.step (h : Pull p S T) (u : Fn J) :
    Pull p (store S u) (store T (u ∘ extend p)) := by
  intro f hf
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hf
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  exact mem_sup.mpr ⟨_,h x hx,_,mem_span_singleton.mpr ⟨c,rfl⟩,rfl⟩

lemma Run.pull (h : Run ⊤ S l Y) (hp : Pull p S T) :
    ∃ Z, Run ⊤ T (l.map (· ∘ extend p)) Z ∧ Pull p Y Z := by
  induction h generalizing T with
  | nil => exact ⟨_,.nil _,hp⟩
  | step hu _ ih =>
    obtain ⟨Z,hz,he⟩ := ih (hp.step _)
    exact ⟨Z,.step (hp.read hu) hz,he⟩

lemma Network.project (p : I → J) (h : Network l f) :
    Network (l.map (· ∘ extend p)) (f ∘ extend p) := by
  have hp : Pull p ⊥ ⊥ := by
    intro g hg
    rw [mem_bot] at hg
    rw [hg]
    exact zero_mem _
  obtain ⟨_,hr,ha⟩ := h
  obtain ⟨Z,hz,he⟩ := hr.pull hp
  exact ⟨Z,hz,he.read ha⟩

def project (p : I → J) (B : Finset (V J)) : Finset (V I) :=
  B.image (fun w => w ∘ p)

lemma Supports.projected (p : I → J) {B : Finset (V J)} (h : Supports B f) :
    Supports (project p B) (f ∘ extend p) := by
  intro x
  obtain ⟨hu,y,hy,he⟩ := h (extend p x)
  constructor
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rw [← form_extend]
    exact hu _ hw
  · refine ⟨y ∘ p, mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
    rw [← form_extend]
    exact he

/-- All data for a hard projected face, with explicit numerical hypotheses. -/
structure HardFace (F : Finset (V J)) (p : I → J) (g ell R t : ℕ) where
  B : Finset (V J)
  price : V J
  D : Set (V I)
  face : Face F B price
  binary : Binary (project p B)
  size : 2^(t+R) ≤ (project p B).card
  reports : ∀ d ∈ D, Flat (project p B) d
  sparse : Obstruction D g ell R
  ell_pos : 0 < ell
  rank_pos : 0 < R
  budget : ell * R ≤ g

variable {F : Finset (V J)} {g ell R t : ℕ}

theorem HardFace.bound (h : HardFace F p g ell R t)
    (hn : Network l f) (hf : Supports F f) : ell*t ≤ l.length := by
  obtain ⟨k,a,hk,ha,hlen⟩ := hn.restrict hf h.face
  have := gate_bound h.sparse h.ell_pos h.rank_pos h.budget
    (hk.project p) (ha.projected p) h.binary h.reports h.size
  rw [List.length_map] at this
  omega

#print axioms HardFace.bound
end
end Astra
