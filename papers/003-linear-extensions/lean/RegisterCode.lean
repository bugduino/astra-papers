import SweepLayout

/-! Fintype control over a fixed bank of binary stacks. Returning none
denotes the last transition. Even that transition performs its edits. -/
namespace Study003.Register
open Sweep

variable {I J Q R : Type}

def act (x : Stacks I) (d : J → Edit I) : Stacks J := fun j => applyEdit x (d j)
def tops (x : Stacks I) := col x 0

structure Code (I : Type) where
  State : Type
  fin : Fintype State
  entry : State
  run : State → Column I → Option State × (I → Edit I)

attribute [instance] Code.fin

namespace Code
variable (p : Code I)

/-- First return, including the final transition. -/
inductive Path : p.State → Stacks I → ℕ → Stacks I → Prop
  | stop {q x d} (h : p.run q (tops x) = (none,d)) : Path q x 1 (act x d)
  | more {q x r d t z} (h : p.run q (tops x) = (some r,d))
      (tail : Path r (act x d) t z) : Path q x (t+1) z

def Runs (x : Stacks I) (t : ℕ) (y : Stacks I) := p.Path p.entry x t y

def atom (f : Column I → I → Edit I) : Code I :=
  ⟨Unit,inferInstance,(),fun _ v => (none,f v)⟩

theorem single (f : Column I → I → Edit I) (x : Stacks I) :
    (atom f).Runs x 1 (act x (f (tops x))) := Path.stop rfl

variable (q : Code I)

def join : Code I where
  State := p.State ⊕ q.State
  fin := inferInstanceAs (Fintype (p.State ⊕ q.State))
  entry := .inl p.entry
  run
    | .inl a,v =>
      let z := p.run a v
      (some (match z.1 with | none => .inr q.entry | some b => .inl b),z.2)
    | .inr b,v =>
      let z := q.run b v
      (z.1.map Sum.inr,z.2)

variable {p q} {x y z : Stacks I} {m n : ℕ}

theorem right (p : Code I) {s : q.State} (h : q.Path s y n z) :
    (p.join q).Path (.inr s) y n z := by
  induction h with
  | stop e => exact Path.stop (by simp [join,e])
  | more e _ ih => exact Path.more (by simp [join,e]) ih

theorem then_path {s : p.State} (h : p.Path s x m y) (g : q.Runs y n z) :
    (p.join q).Path (.inl s) x (m+n) z := by
  induction h with
  | stop e =>
    rw [Nat.one_add]
    exact Path.more (by simp [join,e]) (right p g)
  | more e _ ih =>
    rw [Nat.succ_add]
    exact Path.more (by simp [join,e]) (ih g)

theorem Runs.seq (h : p.Runs x m y) (g : q.Runs y n z) :
    (p.join q).Runs x (m+n) z := then_path h g

end Code

end Study003.Register
