import SweepTape

/-! A synchronous local update of a row of tape cells. The control
at the first cell chooses the update. Each step reads the old cell
and its two neighbors. The row gains one new cell on the right. -/
namespace Study003.Sweep
open Blocks

inductive Cell (A : Type) where
  | boundary
  | data : A → Cell A
  | saved : Option A → A → Cell A
  deriving Fintype

inductive Phase (Q C A : Type) where
  | start : Q → Phase Q C A
  | go : Q → C → Option A → Phase Q C A
  | back : Q → C → A → Phase Q C A
  deriving Fintype

structure Local (Q C A : Type) where
  zero : A
  initial : Q
  accept : Q
  choose : Q → A → Q × C
  update : C → Option A → A → A → A

namespace Local
variable {Q C A : Type} {k : ℕ} (m : Local Q C A)

def rule : Rule (Phase Q C A) (Cell A)
  | .start q, x =>
    let a := match x with | .data a => a | _ => m.zero
    let r := m.choose q a
    (.go r.1 r.2 none, x, .stay)
  | .go q c p, .data a => (.go q c (some a), .saved p a, .right)
  | .go q c p, .boundary =>
    (.back q c m.zero, .data (m.update c p m.zero m.zero), .left)
  | .back q c d, .saved p a => (.back q c a, .data (m.update c p a d), .left)
  | .back q _ _, .boundary => (.start q, .boundary, .right)
  | q, x => (q,x,.stay)

def first (v : List A) := v.head?.getD m.zero

def row (c : C) (p : Option A) : List A → List A
  | [] => [m.update c p m.zero m.zero]
  | a::v => m.update c p a (m.first v) :: row c (some a) v

def next (s : Q × List A) : Q × List A :=
  let r := m.choose s.1 (m.first s.2)
  (r.1,m.row r.2 none s.2)

theorem row_length (c : C) (p : Option A) (v : List A) :
    (m.row c p v).length = v.length+1 := by
  induction v generalizing p with
  | nil => rfl
  | cons a v ih => simp [row,ih]

variable (e : Alphabet (Cell A) k)

def machine := device e (.start m.initial) (.start m.accept) m.rule

def showRow (_m : Local Q C A) (s : Q × List A) :=
  atHead e (.start s.1 : Phase Q C A) [.boundary] (s.2.map Cell.data)

theorem round_trip (z : e.blank = .boundary) (q : Q) (c : C) (p : Option A)
    (u : Cell A) (l : List (Cell A)) (v : List A) :
    (step (m.machine e))^[2*v.length+1]
      (atHead e (.go q c p) (u::l) (v.map Cell.data)) =
    atHead e (.back q c (m.first v)) l (u::(m.row c p v).map Cell.data) := by
  induction v generalizing p u l with
  | nil =>
    simp only [List.map_nil,List.length_nil,mul_zero,zero_add,Function.iterate_one,row,
      List.map_cons,first,List.head?_nil,Option.getD_none]
    rw [pad,z]
    exact left e _ _ m.rule u l [] rfl
  | cons a v ih =>
    rw [List.length_cons,show 2*(v.length+1)+1 = (2*v.length+1+1)+1 by omega,
      Function.iterate_succ_apply,Function.iterate_succ_apply',List.map_cons]
    have R := right e (.start m.initial) (.start m.accept) m.rule (u::l) (v.map Cell.data)
      (q:=.go q c p) (q':=.go q c (some a)) (a:=.data a) (b:=.saved p a) rfl
    change step (m.machine e) _ = _ at R
    rw [R,ih,row,List.map_cons]
    exact left e (.start m.initial) (.start m.accept) m.rule u l _
      (q:=.back q c (m.first v)) (a:=.saved p a) rfl

theorem start_step (z : e.blank = .boundary) (q : Q) (v : List A) :
    step (m.machine e) (m.showRow e (q,v)) =
      atHead e (.go (m.choose q (m.first v)).1 (m.choose q (m.first v)).2 none)
        [.boundary] (v.map Cell.data) := by
  cases v with
  | nil =>
    simp only [showRow,List.map_nil]
    rw [pad e (.start q : Phase Q C A), pad e (.go _ _ _ : Phase Q C A), z]
    exact stay e _ _ m.rule _ _ rfl
  | cons a v =>
    simp only [showRow,List.map_cons]
    exact stay e _ _ m.rule _ _ rfl

theorem single (z : e.blank = .boundary) (s : Q × List A) :
    (step (m.machine e))^[2*s.2.length+3] (m.showRow e s) = m.showRow e (m.next s) := by
  obtain ⟨q,v⟩ := s
  change (step (m.machine e))^[(2*v.length+1+1)+1] _ = _
  rw [Function.iterate_succ_apply,Function.iterate_succ_apply',start_step m e z,
    round_trip m e z _ _ _ _ []]
  exact right e (.start m.initial) (.start m.accept) m.rule [] _ (a:=.boundary) rfl

def duration (n t : ℕ) := (2*n+t+2)*t

theorem many (z : e.blank = .boundary) (s : Q × List A) (t : ℕ) :
    (step (m.machine e))^[duration s.2.length t] (m.showRow e s) =
      m.showRow e (m.next^[t] s) := by
  induction t generalizing s with
  | zero => simp [duration]
  | succ t ih =>
    have h : duration s.2.length (t+1) =
        duration (m.next s).2.length t + (2*s.2.length+3) := by
      simp only [duration,next,row_length]
      ring
    rw [h,Function.iterate_add_apply,single m e z,ih,Function.iterate_succ_apply]

theorem clock {n t : ℕ → ℕ} (hn : Tape.Poly n) (ht : Tape.Poly t) :
    Tape.Poly (fun x => duration (n x) (t x)) :=
  ((((Tape.Poly.const 2).mul hn).add ht).add (.const 2)).mul ht

#print axioms many

end Local
end Study003.Sweep
