import Folded
import Unequal

/-! Theorem 4 and its corollary directly on the representative graph.
The hypothesis here is submodularity in intersection/union form. -/
namespace CubeBound
noncomputable section
open Fold

variable {k : ℕ}

/-- The neighbors after choosing last-bit-zero representatives. -/
def neighbors (k : ℕ) (x : V k) : Set (V k) := {y | FoldAdj k x y}

structure Recoverable (k : ℕ) (h : Set (V k) → ℝ) : Prop where
  empty : h ∅ = 0
  mono : ∀ {A B}, A ⊆ B → h A ≤ h B
  submod : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B
  local_eq : ∀ x, h (neighbors k x ∪ {x}) = h (neighbors k x)

variable {h : Set (V k) → ℝ}

/-- Relabeling preserves diminishing returns. -/
def Recoverable.relabel (p : Recoverable k h) : Info (V k) where
  h := fun S => h (T k '' S)
  nil := by simp [p.empty]
  mono := fun e => p.mono (Set.image_mono e)
  dr := by
    intro W A B e
    rw [Set.image_union, Set.image_union]
    have sub := p.submod (T k '' B) ((T k '' A) ∪ (T k '' W))
    have ab := Set.image_mono (f := T k) e
    rw [← Set.union_assoc, Set.union_eq_self_of_subset_right ab] at sub
    have le : h (T k '' A) ≤ h ((T k '' B) ∩ ((T k '' A) ∪ (T k '' W))) :=
      p.mono fun _ t => ⟨ab t, Or.inl t⟩
    linarith

theorem Recoverable.recovery (p : Recoverable k h) (x : V k) :
    p.relabel.c {x} {y | same k x y ≤ 1} = 0 := by
  have eq : T k '' {y | same k x y ≤ 1} = neighbors k (T k x) := by
    ext y
    change (∃ z, same k x z ≤ 1 ∧ T k z = y) ↔ FoldAdj k (T k x) y
    rw [change_coordinates, T_invol]
    exact ⟨by rintro ⟨z,hz,rfl⟩; simpa using hz, fun hy => ⟨T k y,hy,T_invol k y⟩⟩
  simp only [Info.c, relabel, Set.image_union, Set.image_singleton, eq, p.local_eq, sub_self]

theorem Recoverable.total (p : Recoverable k h) : p.relabel.h Set.univ = h Set.univ := by
  have sur : Function.Surjective (T k) := fun y => ⟨T k y,T_invol k y⟩
  simp [relabel, Set.image_univ_of_surjective sur]

theorem recoverable_information (p : Recoverable k h) (cap : ∀ x, h {x} ≤ 1) :
    2 * h Set.univ ≤ 4^k + 2^k := by
  have l := cube_bound Unit k p.relabel (by
    intro x
    simpa [Recoverable.relabel] using cap (T k x)) p.recovery
  simpa [p.total] using l

theorem recoverable_unequal (p : Recoverable k h) :
    2 * h Set.univ ≤ (1 + 1 / (2 : ℝ)^k) * ∑ x, h {x} := by
  have l := unequal_capacities k p.relabel p.recovery
  rw [p.total] at l
  have eq : (∑ x, p.relabel.h {x}) = ∑ x, h {x} := by
    simp only [Recoverable.relabel, Set.image_singleton]
    exact Equiv.sum_comp (Function.Involutive.toPerm _ (T_invol k)) (fun x => h {x})
  rwa [eq] at l

#print axioms recoverable_information
#print axioms recoverable_unequal
end
end CubeBound
