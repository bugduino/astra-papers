import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr

/-! A finite syntax for programs on natural registers with binary operands.
    Loop variables are de Bruijn indices. The encoding of external inputs is
    specified separately for each closed theorem. No oracle or function literal. -/
namespace PriceTime
open Finset

inductive Poly : (ℕ → ℕ) → Prop
 | num (k : ℕ) : Poly (fun _ => k)
 | var : Poly (fun x => x)
 | sum {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
 | mul {f g} : Poly f → Poly g → Poly (fun n => f n * g n)

structure Ctx (α : Type) where
  size : α → ℕ
  args : α → List ℕ

variable {α : Type} {Γ : Ctx α} {a b d : α → ℕ}

def Small (Γ : Ctx α) (f : α → ℕ) : Prop :=
  ∃ p, Poly p ∧ ∀ x, f x ≤ p (Γ.size x)

namespace Small
theorem num (k : ℕ) : Small Γ (fun _ => k) := ⟨_,.num k,fun _ => le_rfl⟩
theorem size (Γ : Ctx α) : Small Γ Γ.size := ⟨_,.var,fun _ => le_rfl⟩
theorem mono (h : Small Γ a) (m : ∀ x, b x ≤ a x) : Small Γ b := by
  obtain ⟨p,hp,u⟩ := h
  exact ⟨p,hp,fun x => (m x).trans (u x)⟩
theorem add (h : Small Γ a) (g : Small Γ b) : Small Γ (fun x => a x + b x) := by
  obtain ⟨_,hp,u⟩ := h
  obtain ⟨_,hq,v⟩ := g
  exact ⟨_,.sum hp hq,fun x => Nat.add_le_add (u x) (v x)⟩
theorem mul (h : Small Γ a) (g : Small Γ b) : Small Γ (fun x => a x * b x) := by
  obtain ⟨_,hp,u⟩ := h
  obtain ⟨_,hq,v⟩ := g
  exact ⟨_,.mul hp hq,fun x => Nat.mul_le_mul (u x) (v x)⟩
theorem pow (h : Small Γ a) (k : ℕ) : Small Γ (fun x => a x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact num 1
  | succ k ih => simp only [pow_succ]; exact ih.mul h
end Small

def width (v : ℕ) := Nat.log 2 v + 1
theorem natBound (v : ℕ) : v < 2 ^ width v := Nat.lt_pow_succ_log_self (by decide) _
theorem width_le {v k : ℕ} (h : v ≤ 2 ^ k) : width v ≤ k+1 := by
  have := Nat.log_mono_right (b:=2) h
  rw [Nat.log_pow (by decide)] at this
  exact Nat.succ_le_succ this
theorem Small.widths (h : Small Γ a) : Small Γ (fun x => width (a x)) :=
  (h.add (.num 1)).mono fun _ => Nat.succ_le_succ (Nat.log_le_self _ _)

inductive Op
 | plus | minus | times | divide | rem | leq | log | choose
 deriving Repr

def Op.apply (o : Op) (x y : ℕ) :=
  match o with
  | .plus => x+y
  | .minus => x-y
  | .times => x*y
  | .divide => x/y
  | .rem => x%y
  | .leq => if x ≤ y then 1 else 0
  | .log => Nat.log 2 x
  | .choose => if x = 0 then 0 else y

lemma op_width (o : Op) (x y : ℕ) :
    width (o.apply x y) ≤ width x + width y + 1 := by
  apply width_le
  rw [pow_add]
  have hx := natBound x
  have hy := natBound y
  have hm := Nat.mul_le_mul (show x+1 ≤ 2^width x from hx)
    (show y+1 ≤ 2^width y from hy)
  rw [Nat.add_mul,Nat.mul_add,one_mul,mul_one] at hm
  have hd := Nat.div_le_self x y
  have hr := Nat.mod_le x y
  have hl := Nat.log_le_self 2 x
  cases o <;> simp only [Op.apply] <;> try split
  all_goals omega

def advance (init : ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ
 | 0 => init
 | j+1 => step j (advance init step j)

/-- Five straight-line subprograms. Two independent branches each make
    two successive calls at the next lower depth. No program can call
    itself except through this fixed, strictly depth-decreasing recursion. -/
structure ForkOps where
  a : List ℕ → ℕ
  b : List ℕ → ℕ
  c : List ℕ → ℕ
  d : List ℕ → ℕ
  join : List ℕ → ℕ

def ForkOps.go (g : ForkOps) : ℕ → ℕ → ℕ
 | 0, s => s
 | n+1, s =>
   let x := g.go n (g.a [n,s])
   let y := g.go n (g.b [x,n,s])
   let z := g.go n (g.c [n,s])
   let w := g.go n (g.d [z,n,s])
   g.join [w,z,y,x,n,s]

def forkCharge (n s r : ℕ) := (width n + width s + width r + 1)^2
def ForkOps.ticks (g t : ForkOps) : ℕ → ℕ → ℕ
 | 0, s => forkCharge 0 s s
 | n+1, s =>
   let a := g.a [n,s]
   let x := g.go n a
   let b := g.b [x,n,s]
   let y := g.go n b
   let c := g.c [n,s]
   let z := g.go n c
   let d := g.d [z,n,s]
   let w := g.go n d
   let ret := [w,z,y,x,n,s]
   (t.a [n,s] + t.b [x,n,s] + t.c [n,s] + t.d [z,n,s] + t.join ret +
      forkCharge (n+1) s (g.join ret)) +
    (g.ticks t n a + g.ticks t n b + g.ticks t n c + g.ticks t n d)


inductive Code
 | tail (c : Code)
 | val (k : ℕ)
 | arg (k : ℕ)
 | bin (op : Op) (a b : Code)
 | power (a b : Code)
 | last (bound body : Code)
 | total (bound body : Code)
 | loop (length init body : Code)
 | fork (depth init a b c d last : Code)
 deriving Repr

/-- The nonzero predicate is tested for indices 0 through the limit.
    The default return for an empty success set is 0. -/
def Code.run : Code → List ℕ → ℕ
 | .tail c, v => c.run v.tail
 | .val k, _ => k
 | .arg k, v => v[k]?.getD 0
 | .bin op p q, v => op.apply (p.run v) (q.run v)
 | .power p q, v => (p.run v)^(q.run v)
 | .last n p, v => Nat.findGreatest (fun j => p.run (j::v) ≠ 0) (n.run v)
 | .total n p, v => ∑ j ∈ range (n.run v + 1), p.run (j::v)

 | .loop n a p, v => advance (a.run v) (fun j r => p.run (r::j::v)) (n.run v)

 | .fork n s a b c d j, v =>
    (ForkOps.mk a.run b.run c.run d.run j.run).go (n.run v) (s.run v)

/-- Logarithmic-cost register model. Binary arithmetic pays a quadratic
    word charge. A power pays for repeated multiplication. Scans pay
    every iteration, including tests and the partial accumulator width. -/
def Code.time : Code → List ℕ → ℕ
 | .tail c, v => 1+c.time v.tail
 | .val k, _ => width k
 | .arg k, v => k+1+width (v[k]?.getD 0)
 | .bin _ p q, v => p.time v + q.time v + (width (p.run v) + width (q.run v) + 1)^2
 | .power p q, v =>
    let k := q.run v
    p.time v + q.time v + (k+1)*(width (p.run v)*(k+1)+width k+1)^2
 | .last n p, v =>
    n.time v + ∑ j ∈ range (n.run v+1),
      (p.time (j::v)+(width (n.run v)+width (p.run (j::v))+1)^2)
 | .total n p, v =>
    let z := (Code.total n p).run v
    n.time v + ∑ j ∈ range (n.run v+1),
      (p.time (j::v)+(width (n.run v)+width z+1)^2)

 | .loop n a p, v =>
    let k := n.run v
    let r := advance (a.run v) (fun j s => p.run (s::j::v))
    n.time v + a.time v + ∑ j ∈ range k,
      (p.time (r j::j::v)+(width k+width (r j)+width (r (j+1))+1)^2)

 | .fork n s a b c d j, v =>
    n.time v + s.time v +
      (ForkOps.mk a.run b.run c.run d.run j.run).ticks
        (ForkOps.mk a.time b.time c.time d.time j.time) (n.run v) (s.run v)

def Fast (Γ : Ctx α) (f : α → ℕ) : Prop :=
  ∃ c : Code, (∀ x, c.run (Γ.args x) = f x) ∧
    Small Γ (fun x => c.time (Γ.args x)) ∧ Small Γ (fun x => width (f x))

namespace Fast
lemma bits (h : Fast Γ a) : Small Γ (fun x => width (a x)) := by
  obtain ⟨_,_,_,u⟩ := h
  exact u
lemma num (k : ℕ) : Fast Γ (fun _ => k) :=
  ⟨.val k,fun _ => rfl,.num _,.num _⟩
lemma arg (k : ℕ) (u : ∀ x, (Γ.args x)[k]?.getD 0 = a x)
    (h : Small Γ (fun x => width (a x))) : Fast Γ a := by
  refine ⟨.arg k,u,?_,h⟩
  simp only [Code.time,u]
  exact (Small.num _).add h
lemma bin (o : Op) (h : Fast Γ a) (g : Fast Γ b) :
    Fast Γ (fun x => o.apply (a x) (b x)) := by
  obtain ⟨p,ep,tp,wp⟩ := h
  obtain ⟨q,eq,tq,wq⟩ := g
  have h := (wp.add wq).add (.num 1)
  refine ⟨.bin o p q,fun x => by simp only [Code.run,ep,eq],?_,h.mono fun x => op_width ..⟩
  simp only [Code.time,ep,eq]
  exact (tp.add tq).add (h.pow 2)
lemma power (h : Fast Γ a) (g : Fast Γ b) (s : Small Γ b) :
    Fast Γ (fun x => (a x)^(b x)) := by
  obtain ⟨p,ep,tp,wp⟩ := h
  obtain ⟨q,eq,tq,wq⟩ := g
  refine ⟨.power p q,fun x => by simp only [Code.run,ep,eq],?_,?_⟩
  · simp only [Code.time,ep,eq]
    have t := s.add (.num 1)
    exact (tp.add tq).add (t.mul ((((wp.mul t).add wq).add (.num 1)).pow 2))
  · apply ((wp.mul s).add (.num 1)).mono
    intro x
    apply width_le
    rw [pow_mul]
    exact Nat.pow_le_pow_left (natBound _).le _
end Fast
end PriceTime
