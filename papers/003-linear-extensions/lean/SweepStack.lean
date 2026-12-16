import SweepRule
import Mathlib.Data.Fintype.Pi

/-! A fixed finite set of binary stacks. The control sees all top
symbols. Each destination may copy, pop, push, clear, or store one bit.
All sources refer to the old configuration, even under aliasing. -/
namespace Study003.Sweep
open Blocks

abbrev Stacks (I : Type) := I → List Bool
abbrev Column (I : Type) := I → Option Bool

inductive Edit (I : Type) where
  | clear
  | bit : Bool → Edit I
  | copy : I → Edit I
  | pop : I → Edit I
  | push : Bool → I → Edit I
  deriving Fintype

variable {Q I : Type}

def applyEdit (x : Stacks I) : Edit I → List Bool
  | .clear => []
  | .bit b => [b]
  | .copy i => x i
  | .pop i => (x i).tail
  | .push b i => b :: x i

def localEdit (p : Option (Column I)) (a d : Column I) : Edit I → Option Bool
  | .clear => none
  | .bit b => if p.isSome then none else some b
  | .copy i => a i
  | .pop i => d i
  | .push b i => match p with | none => some b | some v => v i

def col (x : Stacks I) (n : ℕ) : Column I := fun i => (x i)[n]?

def prev (x : Stacks I) : ℕ → Option (Column I)
  | 0 => none
  | n+1 => some (col x n)

theorem symbol (x : Stacks I) (n : ℕ) (u : Edit I) :
    localEdit (prev x n) (col x n) (col x (n+1)) u = (applyEdit x u)[n]? := by
  cases u with
  | pop i =>
    change (x i)[n+1]? = (x i).tail[n]?
    cases x i <;> simp
  | _ => cases n <;> simp [localEdit,prev,col,applyEdit]

def Fits (x : Stacks I) (h : ℕ) := ∀ i, (x i).length ≤ h

theorem taller {x : Stacks I} {h : ℕ} (a : Fits x h) (d : I → Edit I) :
    Fits (fun i => applyEdit x (d i)) (h+1) := by
  intro i
  change (applyEdit x (d i)).length ≤ _
  cases d i with
  | clear | bit _ => simp [applyEdit]
  | copy j | pop j | push _ j =>
    have := a j
    simp [applyEdit]; omega

theorem outside {x : Stacks I} {h : ℕ} (a : Fits x h) {i : ℕ} (hi : h ≤ i) :
    col x i = fun _ => none := by
  funext j
  exact List.getElem?_eq_none ((a j).trans hi)

def cells (x : Stacks I) (i : ℕ) : ℕ → List (Column I)
  | 0 => []
  | n+1 => col x i :: cells x (i+1) n

theorem cells_length (x : Stacks I) (i n : ℕ) : (cells x i n).length = n := by
  induction n generalizing i <;> simp [cells, *]

structure Processor (Q I : Type) where
  initial : Q
  accept : Q
  select : Q → Column I → Q × (I → Edit I)

namespace Processor

variable (p : Processor Q I)

def tick (s : Q × Stacks I) : Q × Stacks I :=
  let r := p.select s.1 (col s.2 0)
  (r.1,fun i => applyEdit s.2 (r.2 i))

def sweep : Local Q (I → Edit I) (Column I) where
  zero := fun _ => none
  initial := p.initial
  accept := p.accept
  choose := p.select
  update d b v w i := localEdit b v w (d i)

theorem first (x : Stacks I) (i n : ℕ) (h : Fits x (i+n)) :
    p.sweep.first (cells x i n) = col x i := by
  cases n with
  | zero => exact (outside h (by omega : i+0 ≤ i)).symm
  | succ n => rfl

theorem row (d : I → Edit I) (x : Stacks I) (i n : ℕ) (h : Fits x (i+n)) :
    p.sweep.row d (prev x i) (cells x i n) =
      cells (fun j => applyEdit x (d j)) i (n+1) := by
  induction n generalizing i with
  | zero =>
    rw [cells,Local.row,cells,cells]
    congr 1
    funext j
    have H := symbol x i (d j)
    rw [outside h (by omega : i+0 ≤ i),outside h (by omega : i+0 ≤ i+1)] at H
    exact H
  | succ n ih =>
    have h' : Fits x (i+1+n) := by rwa [show i+1+n = i+(n+1) by omega]
    rw [cells,Local.row,first _ _ _ _ h']
    exact congrArg₂ List.cons (funext fun j => symbol x i (d j)) (ih (i+1) h')

def table (s : Q × Stacks I) (h : ℕ) := (s.1,cells s.2 0 h)

theorem one (s : Q × Stacks I) (h : ℕ) (hs : Fits s.2 h) :
    p.sweep.next (table s h) = table (p.tick s) (h+1) := by
  have fit : Fits s.2 (0+h) := by simpa
  simp only [table,Local.next,first p _ _ _ fit,tick]
  exact Prod.ext rfl (p.row _ s.2 0 h fit)

theorem tables (s : Q × Stacks I) (h t : ℕ) (hs : Fits s.2 h) :
    p.sweep.next^[t] (table s h) = table (p.tick^[t] s) (h+t) := by
  induction t generalizing s h with
  | zero => rfl
  | succ t ih =>
    have ht : Fits (p.tick s).2 (h+1) := taller hs _
    rw [Function.iterate_succ_apply,one _ _ _ hs,ih _ _ ht,
      Function.iterate_succ_apply,show h+1+t = h+(t+1) by omega]

/-- Every sweep gains one cell, even if all stacks shrink. The schedule
therefore depends only on the initial capacity and the step count. -/
theorem simulate {k : ℕ} (e : Alphabet (Cell (Column I)) k) (z : e.blank = .boundary)
    (s : Q × Stacks I) (h t : ℕ) (hs : Fits s.2 h) :
    (step (p.sweep.machine e))^[Local.duration h t] (p.sweep.showRow e (table s h)) =
      p.sweep.showRow e (table (p.tick^[t] s) (h+t)) := by
  have H := p.sweep.many e z (table s h) t
  rw [tables _ _ _ _ hs] at H
  simpa only [table,cells_length] using H

#print axioms simulate

end Processor
end Study003.Sweep
