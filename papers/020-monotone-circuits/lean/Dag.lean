import Circuit
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-! Triangle DAGs and the accounting for shared gates in Section 8. -/
noncomputable section
namespace Comparison
open Finset
open scoped Classical
variable {X Y A E I : Type} {s : ℕ}

/-- A natural-valued ranking enforces acyclicity. The rank need not count
anything, and names are shared across paths. Only a cover is required. -/
structure DAG (X Y A I : Type) (R : X → Y → A → Prop) where
  row : I → X → ℝ
  col : I → Y → ℝ
  root : I
  height : I → ℕ
  full : ∀ x y, row root x ≤ col root y
  step : ∀ i, (∃ a, ∀ x y, row i x ≤ col i y → R x y a) ∨
    ∃ j k, height j < height i ∧ height k < height i ∧
      ∀ x y, row i x ≤ col i y → row j x ≤ col j y ∨ row k x ≤ col k y

/-- Strict comparisons on a finite domain can use weak comparisons,
including all ties in the complementary relation. -/
theorem rank_comparison [Fintype Y] (a : ℝ) (g : Y → ℝ) (y : Y) :
    (↑((univ.filter fun z => a ≤ g z).card) : ℝ) ≤
      ↑((univ.filter fun z => g y < g z).card) ↔ g y < a := by
  rw [Nat.cast_le]
  constructor
  · intro h
    by_contra! h'
    have hsub : univ.filter (fun z => g y < g z) ⊂ univ.filter (fun z => a ≤ g z) := by
      refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,h'.trans (mem_filter.mp hz).2.le⟩, ?_⟩
      intro hi
      have hy := hi (mem_filter.mpr ⟨mem_univ y,h'⟩)
      exact (lt_irrefl _) (mem_filter.mp hy).2
    exact (not_lt_of_ge h) (card_lt_card hsub)
  · intro h
    exact card_le_card fun z hz => mem_filter.mpr
      ⟨mem_univ _,h.trans_le (mem_filter.mp hz).2⟩

namespace Circuit

/-- One position for each operation, two for its incoming wires and one
for the output. A gate operand can jump to a previously used position. -/
abbrev Positions (s : ℕ) := Option (Fin s ⊕ Fin s × Bool)

theorem card_positions (s : ℕ) : Fintype.card (Positions s) = 3*s+1 := by
  simp [Positions,Fintype.card_prod,Fintype.card_sum]
  omega

def wireAt (C : Circuit E s) : Positions s → Wire E s
  | none => C.out
  | some (.inl i) => .gate i
  | some (.inr (i,false)) => C.left i
  | some (.inr (i,true)) => C.right i

/-- Each real gate yields one comparison. No cost depends on the number
of paths, the real values, or a discretization of the operation. -/
theorem comparison_dag [Fintype Y] [Nonempty A] (C : Circuit E s)
    (P : X → E → Bool) (Q : Y → E → Bool) (R : X → Y → A → Prop)
    (sep : ∀ x y, C.eval (Q y) < C.eval (P x))
    (labels : ∀ e, ∃ a, ∀ x y, P x e = true → Q y e = false → R x y a) :
    Nonempty (DAG X Y A (Positions s) R) := by
  let f (i : Positions s) (x : X) := C.val (P x) (C.wireAt i)
  let g (i : Positions s) (y : Y) := C.val (Q y) (C.wireAt i)
  let F (i : Positions s) (x : X) : ℝ := ↑((univ.filter fun z => f i x ≤ g i z).card)
  let G (i : Positions s) (y : Y) : ℝ := ↑((univ.filter fun z => g i y < g i z).card)
  have cut (i : Positions s) (x : X) (y : Y) :
      F i x ≤ G i y ↔ C.val (Q y) (C.wireAt i) < C.val (P x) (C.wireAt i) :=
    rank_comparison (f i x) (g i) y
  refine ⟨⟨F,G,none,fun i => (C.wireAt i).depthIndex,
    fun x y => (cut none x y).mpr (sep x y), ?_⟩⟩
  intro i
  cases hi : C.wireAt i with
  | const r =>
    left
    refine ⟨Classical.arbitrary A,fun x y h => ?_⟩
    have H := (cut i x y).mp h
    simp [hi] at H
  | input e =>
    obtain ⟨a,ha⟩ := labels e
    left
    refine ⟨a,fun x y h => ?_⟩
    have H := (cut i x y).mp h
    rw [hi,val_input,val_input] at H
    cases hp : P x e <;> cases hq : Q y e <;> simp [hp,hq] at H <;> first | exact ha x y hp hq | exact (not_lt_of_ge zero_le_one H).elim
  | gate j =>
    right
    refine ⟨some (.inr (j,false)),some (.inr (j,true)),?_,?_,?_⟩
    · simp only [hi]
      exact Wire.depth_lt (C.ltL j)
    · simp only [hi]
      exact Wire.depth_lt (C.ltR j)
    · intro x y h
      rw [cut,cut]
      have H := (cut i x y).mp h
      rw [hi,val_gate,val_gate] at H
      exact child (C.mono j) H

end Circuit
end Comparison
