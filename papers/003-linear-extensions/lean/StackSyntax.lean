import RegisterScan

/-!
Straight-line wiring, bounded branches and loops over destructive stack
pops. Nat is a stack of one repeated symbol. A Bool is one control bit.
Products place independent stacks side by side. There is no primitive
for reading an address, cloning a stack, or evaluating arbitrary functions.
A loop consumes its input stack and runs its fixed body on the other stacks.
-/
namespace Study003.Stacks
open Tape

abbrev Bits := List Bool

inductive Op : Type → Type → Type 1 where
  | pass : Op A A
  | seq : Op A B → Op B C → Op A C
  | par : Op A B → Op C D → Op (A × C) (B × D)
  | zip : Op ((A × B) × (C × D)) ((A × C) × (B × D))
  | init : Op A (A × Unit)
  | done : Op (A × Unit) A
  | void : Op (Unit × Unit) Unit
  | swap : Op (A × B) (B × A)
  | forget : Op Bool Unit
  | dup : Op Bool (Bool × Bool)
  | flag : Bool → Op Unit Bool
  | zero : Op Unit ℕ
  | inc : Op ℕ ℕ
  | dec : Op ℕ ℕ
  | empty : Op ℕ Bool -- empty test followed by clearing the stack
  | nil : Op Unit Bits
  | push : Bool → Op Bits Bits
  | pop : Op Bits Bits
  | head : Op Bits Bool
  | branch : Op A B → Op A B → Op (Bool × A) B
  | count : Op A A → Op (ℕ × A) A
  | scan : Op A A → Op A A → Op (Bits × A) A

variable {A B C D : Type}

def walk (step : Bool → A → A × ℕ) : Bits → A → A × ℕ
  | [], x => (x,1)
  | b::bs, x =>
    let r := step b x
    let s := walk step bs r.1
    (s.1,1+r.2+s.2)

def repeatOp (step : A → A × ℕ) : ℕ → A → A × ℕ
  | 0, x => (x,1)
  | n+1, x =>
    let r := step x
    let s := repeatOp step n r.1
    (s.1,1+r.2+s.2)

def Op.run {A B : Type} : Op A B → A → B × ℕ
  | .pass,x => (x,1)
  | .seq p q,x =>
    let a := p.run x
    let b := q.run a.1
    (b.1,a.2+b.2+1)
  | .par p q,(x,y) =>
    let a := p.run x
    let b := q.run y
    ((a.1,b.1),a.2+b.2+1)
  | .zip,((a,b),(c,d)) => (((a,c),(b,d)),1)
  | .init,x => ((x,()),1)
  | .done,(x,_) => (x,1)
  | .void,_ => ((),1)
  | .swap,(x,y) => ((y,x),1)
  | .forget,_ => ((),1)
  | .dup,b => ((b,b),1)
  | .flag b,_ => (b,1)
  | .zero,_ => (0,1)
  | .inc,n => (n+1,1)
  | .dec,n => (n-1,1)
  | .empty,n => (decide (n=0),n+1)
  | .nil,_ => ([],1)
  | .push b,x => (b::x,1)
  | .pop,x => (x.tail,1)
  | .head,x => (x.head?.getD false,x.length+1)
  | .branch p q,(b,x) =>
    let z := if b then p.run x else q.run x
    (z.1,z.2+1)
  | .count p,(n,x) => repeatOp p.run n x
  | .scan p q,(bs,x) => walk (fun b => if b then p.run else q.run) bs x

class Size (A : Type) where
  size : A → ℕ
  Port : Type
  fin : Fintype Port
  encode : A → Sweep.Stacks Port

export Size (size encode)
abbrev Ports (A : Type) [Size A] := Size.Port (A:=A)
instance (A : Type) [Size A] : Fintype (Ports A) := Size.fin (A:=A)

instance : Size Unit := ⟨fun _ => 0,Empty,inferInstanceAs (Fintype Empty),fun _ => Empty.elim⟩
instance : Size ℕ :=
  ⟨id,Unit,inferInstanceAs (Fintype Unit),fun n _ => List.replicate n true⟩
instance : Size Bool :=
  ⟨fun _ => 1,Unit,inferInstanceAs (Fintype Unit),fun b _ => [b]⟩
instance : Size Bits :=
  ⟨List.length,Unit,inferInstanceAs (Fintype Unit),fun bs _ => bs⟩
instance [Size A] [Size B] : Size (A × B) :=
  ⟨fun x => size x.1 + size x.2,Ports A ⊕ Ports B,
    inferInstanceAs (Fintype (Ports A ⊕ Ports B)),
    fun x => Register.cat (encode x.1) (encode x.2)⟩

@[simp] theorem szN (n : ℕ) : size n = n := rfl
@[simp] theorem szB (x : Bool) : size x = 1 := rfl
@[simp] theorem szU (x : Unit) : size x = 0 := rfl
@[simp] theorem szL (x : Bits) : size x = x.length := rfl
@[simp] theorem szP [Size A] [Size B] (x : A) (y : B) : size (x,y) = size x + size y := rfl

theorem mono {p : ℕ → ℕ} (h : Poly p) : Monotone p := by
  induction h with
  | id => exact monotone_id
  | const => exact monotone_const
  | add _ _ h g => exact fun _ _ le => Nat.add_le_add (h le) (g le)
  | mul _ _ h g => exact fun _ _ le => Nat.mul_le_mul (h le) (g le)

theorem substPoly {p q : ℕ → ℕ} (h : Poly p) (g : Poly q) : Poly (fun n => p (q n)) := by
  induction h with
  | id => exact g
  | const => exact .const _
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

open Register

variable [Size A] [Size B]

def Compiled (o : Op A B) : Prop :=
  ∃ p : Box (Ports A) (Ports B), ∀ x : A,
    ∃ t, t ≤ 5*(o.run x).2 ∧ p.Runs (encode x) t (encode (o.run x).1)

end Study003.Stacks
