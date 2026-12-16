import Families
import Mathlib.Tactic.DeriveFintype

/-!
Pack k consecutive binary cells into one letter of a finite alphabet.
The block containing the initial head starts exactly at that head.
The low-level simulation keeps the same original binary input tape.
-/
namespace Study003.Blocks
open Tape

abbrev Letter (k : ℕ) := Fin k → Bool
abbrev Bits := ℤ → Bool

inductive Dir where
  | left | stay | right
  deriving Fintype

def Dir.z : Dir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

structure Device (Q : Type) (k : ℕ) where
  start : Q
  accept : Q
  act : Q → Letter k → Q × Letter k × Dir

structure Scene (Q : Type) (k : ℕ) where
  state : Q
  tape : ℤ → Letter k

variable {Q : Type} {k : ℕ}

def pack (k : ℕ) (u : Bits) : ℤ → Letter k := fun i j => u (i*k + j.val)

def step (m : Device Q k) (s : Scene Q k) : Scene Q k :=
  let z := m.act s.state (s.tape 0)
  ⟨z.1,fun i => if i + z.2.2.z = 0 then z.2.1 else s.tape (i + z.2.2.z)⟩

/-- At read i the head is at i. At write i it is at i-1.
At move i the machine has moved i cells in the requested direction. -/
inductive State (Q : Type) (k : ℕ) where
  | read : Q → Letter k → Fin (k+1) → State Q k
  | write : Q → Letter k → Dir → Fin (k+1) → State Q k
  | move : Q → Dir → Fin (k+1) → State Q k
  deriving Fintype

def ready (k : ℕ) (q : Q) : State Q k := .read q (fun _ => false) 0

def action (m : Device Q k) : State Q k → Bool → State Q k × Bool × Dir
  | .read q a i,b =>
    if h : i.val < k then
      (.read q (Function.update a ⟨i.val,h⟩ b) ⟨i.val+1,by omega⟩,b,.right)
    else
      let z := m.act q a
      (.write z.1 z.2.1 z.2.2 (Fin.last k),b,.left)
  | .write q a d i,b =>
    if h : i.val = 0 then (.move q d 0,b,.right)
    else (.write q a d ⟨i.val-1,by omega⟩,a ⟨i.val-1,by omega⟩,.left)
  | .move q d i,b =>
    if h : i.val < k then (.move q d ⟨i.val+1,by omega⟩,b,d)
    else (ready k q,b,.stay)

structure Cursor (Q : Type) (k : ℕ) where
  state : State Q k
  head : ℤ
  tape : Bits

def tickBit (m : Device Q k) (c : Cursor Q k) : Cursor Q k :=
  let z := action m c.state (c.tape c.head)
  ⟨z.1,c.head + z.2.2.z,Function.update c.tape c.head z.2.1⟩

def takeBits (k : ℕ) (u : Bits) (i : ℕ) : Letter k :=
  fun j => if j.val < i then u j.val else false

def reading (q : Q) (u : Bits) (i : Fin (k+1)) : Cursor Q k :=
  ⟨.read q (takeBits k u i.val) i,i.val,u⟩

def fill (a : Letter k) (u : Bits) (i : ℕ) : Bits :=
  fun z => if h : (i : ℤ) ≤ z ∧ z < (k : ℤ) then a ⟨z.toNat,by omega⟩ else u z

def writing (q : Q) (a : Letter k) (d : Dir) (u : Bits) (i : Fin (k+1)) : Cursor Q k :=
  ⟨.write q a d i,(i.val : ℤ)-1,fill a u i.val⟩

def moving (q : Q) (d : Dir) (u : Bits) (i : Fin (k+1)) : Cursor Q k :=
  ⟨.move q d i,i.val*d.z,u⟩

variable (m : Device Q k) (q : Q) (u : Bits) (a : Letter k) (d : Dir)

theorem read_one (j : ℕ) (hj : j < k) :
    tickBit m (reading q u (k:=k) ⟨j,by omega⟩) = reading q u ⟨j+1,by omega⟩ := by
  have H : Function.update (takeBits k u j) ⟨j,hj⟩ (u j) = takeBits k u (j+1) := by
    funext l
    by_cases h : l.val = j
    · have h' : l = ⟨j,hj⟩ := Fin.ext h
      subst l
      simp [takeBits]
    · rw [Function.update_of_ne (show l ≠ ⟨j,hj⟩ from fun t => h (congrArg Fin.val t))]
      simp only [takeBits]
      split <;> split <;> first | rfl | omega
  simp [reading,tickBit,action,hj,H,Dir.z]

theorem turn :
    let z := m.act q (pack k u 0)
    tickBit m (reading q u (Fin.last k)) =
      writing z.1 z.2.1 z.2.2 u (Fin.last k) := by
  have H : takeBits k u k = pack k u 0 := by
    funext j
    simp [takeBits,pack,j.isLt]
  have F (v : Letter k) : fill v u k = u := by
    funext i
    rw [fill,dif_neg (by omega)]
  simp [reading,tickBit,action,H,writing,F,Dir.z,sub_eq_add_neg]

theorem write_one (i : ℕ) (hi : i < k) :
    tickBit m (writing q a d u ⟨i+1,by omega⟩) =
      writing q a d u ⟨i,by omega⟩ := by
  have H : Function.update (fill a u (i+1)) (i:ℤ) (a ⟨i,hi⟩) = fill a u i := by
    funext j
    by_cases h : j = (i:ℤ)
    · subst j
      rw [Function.update_self,fill,dif_pos (by omega)]
      simp
    · rw [Function.update_of_ne h]
      simp only [fill]
      split <;> split <;> first | rfl | omega
  simp [tickBit,writing,action,Dir.z,H,sub_eq_add_neg]

theorem back : tickBit m (writing q a d u 0) = moving q d (fill a u 0) 0 := by
  simp [tickBit,writing,moving,action,Dir.z]

theorem move_one (j : ℕ) (hj : j < k) :
    tickBit m (moving q d u (k:=k) ⟨j,by omega⟩) = moving q d u ⟨j+1,by omega⟩ := by
  simp [tickBit,moving,action,hj,add_mul]

theorem exit_move : tickBit m (moving q d u (Fin.last k)) =
    (⟨ready k q,k*d.z,u⟩ : Cursor Q k) := by
  simp [tickBit,moving,action,Dir.z]

theorem read_many (i : ℕ) (hi : i ≤ k) :
    (tickBit m)^[i] ⟨ready k q,0,u⟩ = reading q u ⟨i,by omega⟩ := by
  induction i with
  | zero =>
    have H : takeBits k u 0 = fun _ => false := by funext l; simp [takeBits]
    simp [reading,H,ready]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega),read_one m q u i hi]

theorem write_many (i : ℕ) (hi : i ≤ k) :
    (tickBit m)^[i] (writing q a d u ⟨i,by omega⟩) = writing q a d u 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply,write_one m q u a d i hi,ih (by omega)]

theorem move_many (i : ℕ) (hi : i ≤ k) :
    (tickBit m)^[i] (moving q d u 0) = moving q d u ⟨i,by omega⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega),move_one m q u d i hi]

def period (k : ℕ) := (k+1)+(k+1)+(k+1)

theorem one_block :
    let z := m.act q (pack k u 0)
    (tickBit m)^[period k] ⟨ready k q,0,u⟩ =
      (⟨ready k z.1,k*z.2.2.z,fill z.2.1 u 0⟩ : Cursor Q k) := by
  have R : (tickBit m)^[k+1] ⟨ready k q,0,u⟩ =
      writing (m.act q (pack k u 0)).1 (m.act q (pack k u 0)).2.1
        (m.act q (pack k u 0)).2.2 u (Fin.last k) := by
    rw [Function.iterate_succ_apply', read_many m q u k le_rfl]
    exact turn m q u
  have W (r : Q) (v : Letter k) (dir : Dir) :
      (tickBit m)^[k+1] (writing r v dir u (Fin.last k)) =
        moving r dir (fill v u 0) 0 := by
    rw [Function.iterate_succ_apply',show Fin.last k = ⟨k,by omega⟩ from rfl,
      write_many m r u v dir k le_rfl,back]
  rw [period,Function.iterate_add_apply,Function.iterate_add_apply,R,W,
    Function.iterate_succ_apply',move_many _ _ _ _ k le_rfl]
  exact exit_move _ _ _ _

#print axioms one_block

end Study003.Blocks
