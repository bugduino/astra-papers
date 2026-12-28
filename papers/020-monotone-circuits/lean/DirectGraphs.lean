import Mathlib.Data.Finset.Card

namespace Comparison.Direct
variable {V : Type} [DecidableEq V] {c : ℕ}

/-- Only the edges induced by the chosen clique, using ordered pairs;
diagonal entries are always false. -/
def clique (K : Finset V) (e : V × V) : Bool :=
  decide (e.1 ≠ e.2 ∧ e.1 ∈ K ∧ e.2 ∈ K)

/-- The complete multipartite graph associated to the coloring. -/
def color (χ : V → Fin c) (e : V × V) : Bool :=
  decide (χ e.1 ≠ χ e.2)

@[simp] theorem clique_iff (K : Finset V) (e : V × V) :
    clique K e = true ↔ e.1 ≠ e.2 ∧ e.1 ∈ K ∧ e.2 ∈ K := by simp [clique]

omit [DecidableEq V] in
@[simp] theorem color_iff (χ : V → Fin c) (e : V × V) :
    color χ e = true ↔ χ e.1 ≠ χ e.2 := by simp [color]

end Comparison.Direct
