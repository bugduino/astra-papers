import Boxes
import Pinning
namespace Astra.Finite
noncomputable section
open Classical Finset Submodule
variable {I J X D C : Type} {d : ℕ}

def Through (a b : Fin d → I) (j : Fin d) := ∀ t, t ≤ j → a t = b t

lemma path_of_through {l : Tape I X} {S : Set X} {leaf : (Fin d → I) → Set X}
    (root : ∀ a, leaf a ⊆ S)
    (step : ∀ a b j, Through a b j →
      ∀ x ∈ leaf a, ∀ y ∈ leaf b, ∀ t ∈ l, t.z x (a j) = t.z y (a j)) :
    Path l d S leaf := by
  induction d generalizing S with
  | zero => exact root
  | succ d ih =>
    intro i
    let T := {x | ∃ a : Fin d → I, x ∈ leaf (Fin.cons i a)}
    refine ⟨T,fun x ⟨a,ha⟩ => root _ ha,?_,ih (fun a x h => ⟨a,h⟩) ?_⟩
    · rintro t ht x ⟨a,ha⟩ y ⟨b,hb⟩
      change t.z x i - t.z y i = 0
      apply sub_eq_zero.mpr
      have same : Through (Fin.cons i a) (Fin.cons i b) 0 :=
        fun j h => by have : j = 0 := le_antisymm h (Fin.zero_le _)
                      simp [this]
      simpa using step _ _ _ same _ ha _ hb _ ht
    · intro a b j eq x hx y hy t ht
      have same : Through (Fin.cons i a) (Fin.cons i b) j.succ := by
        intro u hu
        cases u using Fin.cases with
        | zero => simp
        | succ k => simpa using eq k (Fin.succ_le_succ_iff.mp hu)
      simpa using step _ _ _ same x hx y hy t ht

variable [Fintype I] [Fintype J] [Fintype D]
def nullspace (H : D → V I) : Space I where
  carrier := {x | ∀ j, form x (H j) = 0}
  add_mem' := by
    intro x y hx hy j
    have := hx j
    have := hy j
    simp only [form,Pi.add_apply,add_mul,sum_add_distrib]
    change form x (H j)+form y (H j) = 0
    rw [hx j,hy j,add_zero]
  zero_mem' := fun j => by simp [form]
  smul_mem' := by
    intro c x hx j
    change form (c • x) (H j) = 0
    simp only [form,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    exact mul_eq_zero_of_right _ (hx j)

def reportRows (ix : I → J) (H : D → V I) := fun j => extend ix (H j)
def direction (ix : I → J) (i : I) (s : ℝ) : Unit → V J := fun _ => axis (ix i) s

omit [Fintype D] in
lemma Clean.stable {l : Tape (Option J) (V J)}
    {H : D → V I} {ix : I → J} {p x y : V J} {s : ℝ}
    (hp : Clean l (reportRows ix H) s p)
    (hx : Within x p s) (hy : Within y p s) (g) (hg : g ∈ l.map (crop ix)) :
    g.z x - g.z y ∈ nullspace H := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
  have he (v) (hv : Within v p s) : part ix t.z v - part ix t.z p ∈ nullspace H := by
    intro j
    have h0 : form (grad (t.z v)-grad (t.z p)) (extend ix (H j)) = 0 :=
      by_contra fun e => hp t ht v hv ⟨j,e⟩
    rw [← Function.comp_apply (f:=form _) (g:=extend ix),form_extend] at h0
    exact h0
  have := (nullspace H).sub_mem (he _ hx) (he _ hy)
  rw [sub_sub_sub_cancel_right] at this
  exact this

omit [Fintype I] in
lemma Clean.fixed {l : Tape (Option J) (V J)} {ix : I → J} {i : I} {u : ℝ}
    (hu : u ≠ 0) {p x : V J} {s : ℝ}
    (hp : Clean l (direction ix i u) s p)
    (hx : Within x p s) (g) (hg : g ∈ l.map (crop ix)) :
    g.z x i = g.z p i := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
  have he : form (grad (t.z x) - grad (t.z p)) (axis (ix i) u) = 0 :=
    by_contra fun e => hp _ ht x hx ⟨(),e⟩
  simp [form,axis,mul_ite,hu,sub_eq_zero] at he
  exact he

def label (report : (I → Bool) → C) (a : Fin d → I) (y : I → Bool) :=
  (report y, y ∘ a)

def regularLeaf {l : Tape (Option J) (V J)}
    (ix : I → J) (H : D → V I)
    (center : C → V J) (test : (Fin d → I) → (Fin d → Bool) → C → Fin d → V J)
    (sgn : Bool → ℝ) (s : ℝ) (scale : Fin d → ℝ) (a : Fin d → I)
    (c : C × (Fin d → Bool)) : Set (V J) :=
  {x | (Clean l (reportRows ix H) s (center c.1) ∧ Within x (center c.1) s) ∧
    ∀ j, Clean l (direction ix (a j) (sgn (c.2 j))) (scale j) (test a c.2 c.1 j) ∧
      Within x (test a c.2 c.1 j) (scale j)}

def Causal (test : (Fin d → I) → (Fin d → Bool) → C → Fin d → V J) :=
  ∀ c a b v w j, Through a b j → Through v w j → test a v c j = test b w c j

theorem regular_path {l : Tape (Option J) (V J)}
    (report : (I → Bool) → C) (ix : I → J) (H : D → V I)
    (center : C → V J) (test : (Fin d → I) → (Fin d → Bool) → C → Fin d → V J)
    (causal : Causal test) (sgn : Bool → ℝ) (nz : ∀ v, sgn v ≠ 0)
    (s : ℝ) (scale : Fin d → ℝ) (y : I → Bool) :
    ∃ S, Safe S (nullspace H) (l.map (crop ix)) ∧ Path (l.map (crop ix)) d S
      (fun a => regularLeaf (l:=l) ix H center test sgn s scale a (label report a y)) := by
  refine ⟨{x | Clean l (reportRows ix H) s (center (report y)) ∧ Within x (center (report y)) s},
    fun g hg x hx z hz => hx.1.stable hx.2 hz.2 g hg,
    path_of_through (fun _ _ h => h.1) ?_⟩
  intro a b j eq x hx z hz g hg
  have same : Through (y ∘ a) (y ∘ b) j := fun u hu => congrArg y (eq u hu)
  have ex := (hx.2 j).1.fixed (nz _) (hx.2 j).2 _ hg
  have ez := (hz.2 j).1.fixed (nz _) (hz.2 j).2 _ hg
  dsimp only [label] at ex ez
  rw [causal _ _ _ _ _ _ eq same,eq j le_rfl] at ex
  rw [eq j le_rfl]
  exact ex.trans ez.symm

end
end Astra.Finite
