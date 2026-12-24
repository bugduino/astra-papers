import LeafChamber
import CodeGroup
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
namespace Plan
variable {A S T P Q I J : Type} [AddCommGroup A] [AddCommGroup S] [AddCommGroup T]
  [AddCommGroup P] [AddCommGroup Q] [Fintype S] [Fintype T] [Fintype A]

def additive (f : Plan A S P I) := ∀ p q, f.read (p+q) = f.read p + f.read q

theorem leaf_additive (A : Type) [AddCommGroup A] [Fintype A] : (leaf A).additive :=
  fun _ _ => rfl

variable {f : Plan A S P I} {g : Plan A T Q J}
theorem additive.parts_sum (hf : f.additive) (hg : g.additive) (u v : P × Q) :
    parts f g (u+v) = parts f g u + parts f g v := by
  funext k
  cases k with
  | inl i => exact congrFun (hf u.1 v.1) i
  | inr j => exact congrFun (hg u.2 v.2) j

theorem additive.copy (hf : f.additive) (hg : g.additive) : (f.copy g).additive :=
  hf.parts_sum hg

theorem additive.splitLetter (hf : f.additive) (hg : g.additive) :
    (f.splitLetter g).additive := hf.parts_sum hg

end Plan
namespace Plan
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A] [Fintype A]
  [DecidableEq A] {S P I : R → Type} [∀ i, AddCommGroup (S i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Fintype (S i)]
  (F : ∀ i, Plan A (S i) (P i) (I i)) {r : ℕ}

def allPorts (p : ∀ i, P i) (j : Σ i, I i) := (F j.1).read (p j.1) j.2

def portMap (ha : ∀ i, (F i).additive) : (∀ i, P i) →+ ((Σ i, I i) → A) :=
  AddMonoidHom.mk' (allPorts F) (fun x y => funext fun j => congrFun (ha j.1 (x j.1) (y j.1)) j.2)

variable (ha : ∀ i, (F i).additive) (M : LinearHalf R A r)
def support (ha : ∀ i, (F i).additive) (M : LinearHalf R A r) :=
  (reference (fun i => (F i).atHeight 0) M).map (portMap F ha)

omit [DecidableEq R] [DecidableEq A] in
theorem corresponds (p : (Σ i, I i) → A) : p ∈ support F ha M ↔
    ∃ x, signal F M.toHalfCode x = p := by
  constructor
  · rintro ⟨_,⟨⟨x,s⟩,hx,rfl⟩,rfl⟩
    exact ⟨(⟨x,hx⟩,s),rfl⟩
  · rintro ⟨⟨⟨x,hx⟩,s⟩,rfl⟩
    exact ⟨_,⟨(x,s),hx,rfl⟩,rfl⟩

end Plan
end Candidate.Row
