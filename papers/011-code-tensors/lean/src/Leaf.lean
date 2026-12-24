import Codes
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Prod
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {A S T P Q : Type} [AddCommGroup A] [AddCommGroup S] [AddCommGroup T]
  [AddCommGroup P] [AddCommGroup Q]

/-- One fixed ordering direction. Seeds parametrize every full
assignment bijectively over its input letter. Only the exposed
coordinates survive the projection cut at height t. -/
structure Scheme (A S P : Type) [AddCommGroup A] [AddCommGroup S] [AddCommGroup P] where
  height : ℝ
  send : A → S → P
  proj : ℝ → P → P
  disjoint : ∀ a b s t, send a s = send b t → a = b ∧ s = t
  add : ∀ a b s t, send (a+b) (s+t) = send a s + send b t
  linear : ∀ c x y, proj c (x+y) = proj c x + proj c y
  reveals : ∀ c, c ≤ height → ∀ a s, proj c (send a s) = 0 → a = 0
  hidden : ∀ c, height < c → ∀ a, ∃ s, proj c (send a s) = 0

def single (A : Type) [AddCommGroup A] (h : ℝ) : Scheme A PUnit A where
  height := h
  send a _ := a
  proj c x := if c ≤ h then x else 0
  disjoint _ _ _ _ he := ⟨he,Subsingleton.elim _ _⟩
  add _ _ _ _ := rfl
  linear c x y := by split <;> simp
  reveals _ hc _ _ e := by simpa [hc] using e
  hidden c hc a := ⟨PUnit.unit, if_neg (not_le.mpr hc)⟩

namespace Scheme
variable (F : Scheme A S P) (G : Scheme A T Q)
def see (c : ℝ) (a : A) (s : S) := F.proj c (F.send a s)

theorem see_add (c : ℝ) (a b : A) (s t : S) :
    F.see c (a+b) (s+t) = F.see c a s + F.see c b t := by
  rw [see,F.add,F.linear]; rfl

theorem see_zero (c : ℝ) : F.see c 0 0 = 0 := by
  have E := F.see_add c 0 0 0 0
  rw [zero_add,zero_add] at E
  exact (add_left_cancel ((add_zero _).trans E).symm)

theorem see_diff (c : ℝ) (a b : A) (s t : S) :
    F.see c (a-b) (s-t) = F.see c a s - F.see c b t := by
  rw [eq_sub_iff_add_eq,← F.see_add,sub_add_cancel,sub_add_cancel]

theorem recover {c : ℝ} (hc : c ≤ F.height) {a b : A} {s t : S}
    (e : F.see c a s = F.see c b t) : a = b := by
  apply sub_eq_zero.mp
  apply F.reveals c hc (a-b) (s-t)
  exact (F.see_diff c a b s t).trans (sub_eq_zero.mpr e)

end Scheme
end Candidate.Row
