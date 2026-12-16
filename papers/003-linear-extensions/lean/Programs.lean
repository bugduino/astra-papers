import SourceWork

/-!
A finite description for each fixed source. The transition table is a
vector, with two entries per state. Witness width and clock are syntax
trees. The description contains no function-valued data. Compiling it
to a Boolean circuit and its output wire is executable.
-/
namespace Study003.Tape

inductive Expr where
  | num (c : ℕ)
  | input
  | add (x y : Expr)
  | mul (x y : Expr)

namespace Expr

def eval : Expr → ℕ → ℕ
  | .num c,_ => c
  | .input,n => n
  | .add x y,n => x.eval n + y.eval n
  | .mul x y,n => x.eval n * y.eval n

def ops : Expr → ℕ
  | .num _ | .input => 1
  | .add x y | .mul x y => x.ops + y.ops + 1

/-- A bound for intermediate values, including in a term multiplied by zero. -/
def bound : Expr → ℕ → ℕ
  | .num c,_ => c
  | .input,n => n
  | .add x y,n | .mul x y,n =>
    x.bound n + y.bound n + x.bound n * y.bound n

theorem poly (e : Expr) : Poly e.eval := by
  induction e with
  | num c => exact Poly.const c
  | input => exact Poly.id
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g

theorem bound_poly (e : Expr) : Poly e.bound := by
  induction e with
  | num c => exact Poly.const c
  | input => exact Poly.id
  | add _ _ h g | mul _ _ h g => exact (h.add g).add (h.mul g)

theorem eval_le (e : Expr) (n : ℕ) : e.eval n ≤ e.bound n := by
  induction e with
  | num | input => exact le_rfl
  | add _ _ h g => exact (Nat.add_le_add h g).trans (Nat.le_add_right ..)
  | mul _ _ h g => exact (Nat.mul_le_mul h g).trans (Nat.le_add_left ..)

theorem realize {f : ℕ → ℕ} (h : Poly f) : ∃ e : Expr, e.eval = f := by
  induction h with
  | const c => exact ⟨.num c,rfl⟩
  | id => exact ⟨.input,rfl⟩
  | add _ _ h g =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := g
    exact ⟨.add x y,rfl⟩
  | mul _ _ h g =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := g
    exact ⟨.mul x y,rfl⟩
end Expr

structure Instruction (s : ℕ) where
  next : Fin s
  write : Bool
  move : ℤ
  local_move : -1 ≤ move ∧ move ≤ 1

structure Table (s : ℕ) where
  start : Fin s
  accept : Fin s
  data : Vector (Instruction s × Instruction s) s

namespace Table
variable {s : ℕ}

def get (t : Table s) (i : Fin s) (b : Bool) : Instruction s :=
  let pair := t.data[i.val]
  if b then pair.2 else pair.1

def machine (t : Table s) : Machine s :=
  ⟨t.start, t.accept, fun i b => (get t i b).next, fun i b => (get t i b).write,
    fun i b => (get t i b).move, fun i b => (get t i b).local_move⟩

def row (m : Machine s) (a : Fin s × Bool) : Instruction s :=
  ⟨m.next a.1 a.2, m.write a.1 a.2, m.move a.1 a.2, m.local_move a.1 a.2⟩

def tabulate (m : Machine s) : Table s :=
  ⟨m.start,m.accept,Vector.ofFn (fun i => (row m (i,false),row m (i,true)))⟩

theorem lookup (m : Machine s) (i : Fin s) (b : Bool) :
    (tabulate m).get i b = row m (i,b) := by
  unfold get tabulate
  cases b <;> simp [Vector.getElem_ofFn]

theorem realize (m : Machine s) : (tabulate m).machine = m := by
  unfold machine
  simp only [lookup,row]
  rfl
end Table

structure Program where
  states : ℕ
  table : Table states
  width : Expr
  ticks : Expr

namespace Program
open Work Compiler Gates

def family (p : Program) : Family :=
  ⟨p.states,p.table.machine,p.width.eval,p.ticks.eval,p.width.poly,p.ticks.poly⟩

theorem realize (p : Family) : ∃ d : Program, d.family = p := by
  obtain ⟨s,m,w,t,hw,ht⟩ := p
  obtain ⟨a,rfl⟩ := Expr.realize hw
  obtain ⟨b,rfl⟩ := Expr.realize ht
  exact ⟨⟨s,Table.tabulate m,a,b⟩,by simp [family,Table.realize]⟩

variable (p : Program)

structure Code (n : ℕ) where
  wires : ℕ
  gates : Circuit n wires
  output : Fin wires

/-- Evaluate the clock and width once, construct the input and step
layers, then unroll once and read the output wire. -/
def generate (x : List Bool) : Code (p.width.eval x.length) :=
  let v := p.family.circuit x
  let c := v.unroll
  ⟨c.width, c.circuit, c.read v.accept⟩

def work (x : List Bool) := x.length + p.width.ops + p.ticks.ops + sourceCost p.family x

def limit (n : ℕ) := n + p.width.ops + p.ticks.ops + sourceLimit p.family n

theorem generation :
    Poly p.limit ∧ ∀ x : List Bool,
    p.work x ≤ p.limit x.length ∧
    ∀ w : Env (p.width.eval x.length),
      (p.generate x).gates.eval w (p.generate x).output = true ↔
      accepts p.table.machine (p.ticks.eval x.length)
        (load x (p.width.eval x.length)) w := by
  refine ⟨((Poly.id.add (.const _)).add (.const _)).add (source_poly _),fun x => ?_⟩
  obtain ⟨h,g⟩ := (source p.family).2 x
  exact ⟨Nat.add_le_add_left h _,g⟩

theorem generated_count (x : List Bool) :
    Fintype.card ((p.generate x).gates.Accepted (p.generate x).output) = p.family.accepted x :=
  ((p.family.circuit x).count_eq).trans (p.family.accepted_eq x)

#print axioms generate
#print axioms realize
#print axioms generation
#print axioms generated_count
end Program
end Study003.Tape
