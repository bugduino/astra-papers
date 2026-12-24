import Steps
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {A S T P Q I J : Type} [AddCommGroup A] [AddCommGroup S] [AddCommGroup T]
  [AddCommGroup P] [AddCommGroup Q] [Fintype S] [Fintype T] [Fintype A]

/-- A fixed encoding with separately named leaf occurrences. Heights may be
changed to implement any tie-breaking order without changing any encoded word. -/
structure Plan (A S P I : Type) [AddCommGroup A] [AddCommGroup S] [AddCommGroup P]
    [Fintype S] [Fintype A] where
  read : P → I → A
  inj : Function.Injective read
  atHeight : (I → ℝ) → Scheme A S P
  independent : ∀ h k, (atHeight h).send = (atHeight k).send
  projects : ∀ h c x y, (atHeight h).proj c x = (atHeight h).proj c y ↔
    ∀ i, c ≤ h i → read x i = read y i
  whole : ∀ h, (atHeight h).wholeLetters

namespace Plan

def leaf (A : Type) [AddCommGroup A] [Fintype A] : Plan A PUnit A Unit where
  read x _ := x
  inj _ _ e := congrFun e ()
  atHeight h := single A (h ())
  independent _ _ := rfl
  projects h c x y := by
    change ((if c ≤ h () then x else 0) = (if c ≤ h () then y else 0)) ↔ _
    by_cases H : c ≤ h () <;> simp [H]
  whole h := Scheme.single_whole _ _

variable (f : Plan A S P I) (g : Plan A T Q J)
def parts (z : P × Q) : I ⊕ J → A := Sum.elim (f.read z.1) (g.read z.2)

theorem parts_inj : Function.Injective (parts f g) := by
  intro x y he
  exact Prod.ext (f.inj (funext fun i => congrFun he (.inl i)))
    (g.inj (funext fun j => congrFun he (.inr j)))

theorem parts_eq (h : I ⊕ J → ℝ) (c : ℝ) (x y : P × Q) :
    ((f.atHeight (h ∘ Sum.inl)).proj c x.1,(g.atHeight (h ∘ Sum.inr)).proj c x.2) =
    ((f.atHeight (h ∘ Sum.inl)).proj c y.1,(g.atHeight (h ∘ Sum.inr)).proj c y.2) ↔
    ∀ i, c ≤ h i → parts f g x i = parts f g y i := by
  rw [Prod.mk.injEq,f.projects,g.projects]
  constructor
  · intro E i
    cases i with
    | inl a => exact E.1 a
    | inr a => exact E.2 a
  · intro e
    exact ⟨fun i => e (.inl i),fun j => e (.inr j)⟩

def copy : Plan A (S × T) (P × Q) (I ⊕ J) where
  read := parts f g
  inj := parts_inj f g
  atHeight h := (f.atHeight (h ∘ Sum.inl)).copy (g.atHeight (h ∘ Sum.inr))
  independent h k := by
    funext a z
    simp only [Scheme.copy,f.independent (h ∘ Sum.inl) (k ∘ Sum.inl),
      g.independent (h ∘ Sum.inr) (k ∘ Sum.inr)]
  projects := parts_eq f g
  whole _ := (f.whole _).copy (g.whole _)

def splitLetter : Plan A (A × S × T) (P × Q) (I ⊕ J) where
  read := parts f g
  inj := parts_inj f g
  atHeight h := (f.atHeight (h ∘ Sum.inl)).splitLetter (g.atHeight (h ∘ Sum.inr))
  independent h k := by
    funext a z
    simp only [Scheme.splitLetter,f.independent (h ∘ Sum.inl) (k ∘ Sum.inl),
      g.independent (h ∘ Sum.inr) (k ∘ Sum.inr)]
  projects := parts_eq f g
  whole _ := (f.whole _).splitLetter (g.whole _)

end Plan
end Candidate.Row
