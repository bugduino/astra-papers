import Growth

/-!
# Ordinary gates and the question in §7 of Ikenmeyer et al.

A circuit is represented by its output expression, with identical subgraphs
shared. Every NOT is an actual unary gate. We count each internal gate once.
We allow constants, which can add at most two nodes to the total node count.
-/

namespace Hazard
noncomputable section
open Classical Finset
variable {I : Type}

/-- Gate tables on the three signals. True labels OR, false labels AND. -/
def ternary (b : Bool) (x y : Option Bool) : Option Bool :=
  if x = some b ∨ y = some b then some b
  else if x = some (!b) ∧ y = some (!b) then some (!b) else none

def Circuit.run : Circuit I → Word I → Option Bool
  | .con a, _ => some a
  | .inp i, w => w i
  | .neg p, w => (p.run w).map Bool.not
  | .gate b p q, w => ternary b (p.run w) (q.run w)

theorem table (b : Bool) (x y : Option Bool) (v : Bool) :
    ternary b x y = some v ↔
      if v = b then x = some v ∨ y = some v else x = some v ∧ y = some v := by
  cases b <;> cases v <;> cases x <;> cases y <;>
    repeat' first | (rename_i t; cases t) | decide

def E.realize : E I → Circuit I
  | .con b => .con b
  | .lit i true => .inp i
  | .lit i false => .neg (.inp i)
  | .gate b p q => .gate b p.realize q.realize

theorem E.realize_eval (e : E I) (x : I → Bool) : e.realize.eval x = e.eval x := by
  induction e with
  | con => rfl
  | lit i a => cases a <;> rfl
  | gate b p q hp hq => simp only [realize, Circuit.eval, eval, hp, hq]

theorem E.realize_run (e : E I) (w : Word I) (v : Bool) :
    e.realize.run w = some v ↔ e.stable w v := by
  induction e with
  | con a => simp [realize,Circuit.run,stable]
  | lit i a =>
    cases a <;> simp only [realize, Circuit.run, stable, need, if_true, Bool.false_eq_true, if_false]
    cases w i with
    | none => simp
    | some b => cases b <;> cases v <;> decide
  | gate b p q hp hq =>
    simp only [realize, Circuit.run, stable, table, hp, hq]

/-- Count a shared negation of the same input only once. -/
theorem E.cover [Fintype I] (e : E I) :
    e.realize.nodes ⊆ e.nodes.image realize ∪ univ.image Circuit.inp := by
  induction e with
  | con a => simp [nodes, Circuit.nodes, realize]
  | lit i a => cases a <;> intro t ht <;> simp [nodes, Circuit.nodes, realize] at ht ⊢ <;>
      rcases ht with rfl | rfl <;> simp
  | gate b p q hp hq =>
    intro t ht
    rw [realize, Circuit.nodes] at ht
    rw [nodes, image_insert, image_union]
    rcases mem_insert.mp ht with rfl | ht
    · exact mem_union_left _ (mem_insert_self _ _)
    rcases mem_union.mp ht with ht|ht
    · specialize hp ht
      simp only [mem_union, mem_insert] at *
      tauto
    · specialize hq ht
      simp only [mem_union, mem_insert] at *
      tauto

theorem E.realize_size [Fintype I] (e : E I) :
    e.realize.size ≤ e.size + Fintype.card I := by
  exact (card_le_card e.cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_image_le.trans (le_of_eq card_univ))))

def Circuit.internal : Circuit I → Bool
  | .neg _ | .gate _ _ _ => true
  | _ => false

def Circuit.gates (e : Circuit I) : ℕ := (e.nodes.filter (fun t => t.internal = true)).card

theorem Circuit.gates_le (e : Circuit I) : e.gates ≤ e.size := card_le_card (filter_subset _ _)

theorem Circuit.size_le [Fintype I] (e : Circuit I) :
    e.size ≤ e.gates + Fintype.card I + 2 := by
  have sub : e.nodes ⊆ (e.nodes.filter (fun t => t.internal = true) ∪ univ.image Circuit.inp)
      ∪ univ.image Circuit.con := by
    intro t ht
    cases t <;> simp [internal,ht]
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · exact (card_union_le _ _).trans (Nat.add_le_add (le_refl _)
      (card_image_le.trans (le_of_eq card_univ)))
  · exact card_image_le.trans (by simp)

end
end Hazard
