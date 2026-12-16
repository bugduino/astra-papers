import Majority

/-!
A finite language for one part of the complexity proof. Programs have
no function-valued fields. Integer expressions use only addition,
truncated subtraction, multiplication and reads of loop indices.
Bit probes walk lists. Quantifiers are loops over one of three ranges.
The machine reads a unary prefix, updates a vector of that length in
synchronous rounds, and returns a Boolean. A program is independent of
the lengths of the tapes on which it is run.
-/
namespace Study003.Bounded
open Uniform Uniform.Run Representation Tape

structure Data where
  xs : List Bool
  cert : List Bool
  aux : List Bool
  dim : ℕ

inductive Bank where | input | witness | vector
inductive Span where | base | extra | bits

def Bank.bits (d : Data) : Bank → List Bool
  | .input => d.xs
  | .witness => d.cert
  | .vector => d.aux

def Span.size (d : Data) : Span → ℕ
  | .base => d.dim
  | .extra => d.dim + 1
  | .bits => width d.xs.length

inductive Term where
  | lit (v : ℕ)
  | reg (i : ℕ)
  | len
  | dim
  | add (x y : Term)
  | sub (x y : Term)
  | mul (x y : Term)

abbrev Stack := List ℕ

def Term.read (d : Data) (s : Stack) : Term → ℕ
  | .lit v => v
  | .reg i => s[i]?.getD 0
  | .len => d.xs.length
  | .dim => d.dim
  | .add x y => x.read d s + y.read d s
  | .sub x y => x.read d s - y.read d s
  | .mul x y => x.read d s * y.read d s

/-- A register at depth i costs up to i+1 list cells to read. -/
def Term.ops : Term → ℕ
  | .reg i => i+1
  | .add x y | .sub x y | .mul x y => x.ops + y.ops + 1
  | _ => 1

inductive Form where
  | bit (bank : Bank) (i : Term)
  | eq (i j : Term)
  | lt (i j : Term)
  | neg (p : Form)
  | and (p q : Form)
  | or (p q : Form)
  | iffB (p q : Form)
  | imp (p q : Form)
  | all (n : Span) (p : Form)
  | ex (n : Span) (p : Form)

def pair (op : Bool → Bool → Bool) (x y : Run) : Run :=
  ⟨op x.value y.value,x.cost+y.cost+2⟩

def Form.run (d : Data) (s : Stack) : Form → Run
  | .bit bank i =>
    let z := seek (bank.bits d) (i.read d s)
    ⟨z.value,z.cost+i.ops⟩
  | .eq i j => ⟨decide (i.read d s = j.read d s),i.ops+j.ops+1⟩
  | .lt i j => ⟨decide (i.read d s < j.read d s),i.ops+j.ops+1⟩
  | .neg p =>
    let z := p.run d s
    ⟨!z.value,z.cost+1⟩
  | .and p q => pair (· && ·) (p.run d s) (q.run d s)
  | .or p q => pair (· || ·) (p.run d s) (q.run d s)
  | .iffB p q => pair (· == ·) (p.run d s) (q.run d s)
  | .imp p q => pair (fun a b => !a || b) (p.run d s) (q.run d s)
  | .all n p =>
    let z := every (fun i : Fin (n.size d) => p.run d (i.val::s)) (List.finRange _)
    ⟨z.value,z.cost + 2*n.size d + 1⟩
  | .ex n p =>
    let z := someBit (fun i : Fin (n.size d) => p.run d (i.val::s)) (List.finRange _)
    ⟨z.value,z.cost + 2*n.size d + 1⟩

def Holds (d : Data) (s : Stack) (p : Form) := (p.run d s).value = true

variable (d : Data) (s : Stack) (p q : Form) (i j : Term)

@[simp] theorem hbit (b : Bank) :
    Holds d s (.bit b i) ↔ ((b.bits d)[i.read d s]?).getD false = true := by
  simp only [Holds,Form.run,(seek_eq _ _).1]

@[simp] theorem heq : Holds d s (.eq i j) ↔ i.read d s = j.read d s := by
  simp [Holds,Form.run]

@[simp] theorem hlt : Holds d s (.lt i j) ↔ i.read d s < j.read d s := by
  simp [Holds,Form.run]

@[simp] theorem hneg : Holds d s (.neg p) ↔ ¬Holds d s p := by
  simp [Holds,Form.run]

@[simp] theorem hand : Holds d s (.and p q) ↔ Holds d s p ∧ Holds d s q := by
  simp [Holds,Form.run,pair]

@[simp] theorem hor : Holds d s (.or p q) ↔ Holds d s p ∨ Holds d s q := by
  simp [Holds,Form.run,pair]

@[simp] theorem hiff : Holds d s (.iffB p q) ↔ (Holds d s p ↔ Holds d s q) := by
  simp only [Holds,Form.run,pair,beq_iff_eq]
  exact Bool.eq_iff_iff

@[simp] theorem himp : Holds d s (.imp p q) ↔ (Holds d s p → Holds d s q) := by
  simp [Holds,Form.run,pair,or_iff_not_imp_left]

@[simp] theorem hall (n : Span) :
    Holds d s (.all n p) ↔ ∀ i : Fin (n.size d), Holds d (i.val::s) p := by
  simp [Holds,Form.run,every_eq]

@[simp] theorem hex (n : Span) :
    Holds d s (.ex n p) ↔ ∃ i : Fin (n.size d), Holds d (i.val::s) p := by
  simp [Holds,Form.run,some_eq]

def Bound (d : Data) (m : ℕ) :=
  d.dim ≤ m ∧ d.xs.length ≤ m ∧ d.cert.length ≤ m ∧ d.aux.length ≤ m ∧
  d.dim+1 ≤ m ∧ width d.xs.length ≤ m

variable {d s i j p q} {m : ℕ}

theorem Bound.span (h : Bound d m) (r : Span) : r.size d ≤ m := by
  cases r
  · exact h.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

theorem Bound.length (h : Bound d m) (r : Bank) : (r.bits d).length ≤ m := by
  cases r
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1

def Term.bound (m : ℕ) : Term → ℕ
  | .lit v => v
  | .reg _ | .len | .dim => m
  | .add a b | .sub a b => a.bound m + b.bound m
  | .mul a b => a.bound m * b.bound m

theorem Term.range (d : Data) (s : Stack) (t : Term) (h : Bound d m) (hh : ∀ i ∈ s, i ≤ m) :
    t.read d s ≤ t.bound m := by
  induction t with
  | lit => exact le_rfl
  | reg i =>
    simp only [read,bound]
    cases he : s[i]? with
    | none => exact Nat.zero_le _
    | some v => exact hh _ (List.mem_of_getElem? he)
  | len => exact h.2.1
  | dim => exact h.1
  | add _ _ u v => exact Nat.add_le_add u v
  | sub _ _ u _ => exact (Nat.sub_le _ _).trans (u.trans (Nat.le_add_right _ _))
  | mul _ _ u v => exact Nat.mul_le_mul u v

theorem Term.poly {f : ℕ → ℕ} (h : Poly f) (t : Term) : Poly (fun n => t.bound (f n)) := by
  induction t with
  | lit => exact .const _
  | reg | dim | len => exact h
  | add _ _ u v | sub _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v

def Form.budget (m : ℕ) : Form → ℕ
  | .bit _ i => (m+1)+i.ops
  | .eq i j | .lt i j => i.ops+j.ops+1
  | .neg p => p.budget m+1
  | .and p q | .or p q | .iffB p q | .imp p q => p.budget m + q.budget m + 2
  | .all _ p | .ex _ p => loop m (p.budget m) + 2*m+1

theorem Form.poly {f : ℕ → ℕ} (h : Poly f) (p : Form) : Poly (fun n => p.budget (f n)) := by
  induction p with
  | bit => exact (h.add (.const 1)).add (.const _)
  | eq | lt => exact .const _
  | neg _ u => exact u.add (.const _)
  | and _ _ u v | or _ _ u v | iffB _ _ u v | imp _ _ u v => exact (u.add v).add (.const _)
  | all _ _ u | ex _ _ u =>
    exact ((loop_poly h u).add ((Poly.const 2).mul h)).add (.const 1)

theorem Form.cost (h : Bound d m) (p : Form) (s : Stack) :
    (p.run d s).cost ≤ p.budget m := by
  induction p generalizing s with
  | bit b t => exact Nat.add_le_add_right ((seek_eq _ _).2.trans
      (Nat.succ_le_succ (h.length b))) _
  | eq | lt => exact le_rfl
  | neg _ u => exact Nat.succ_le_succ (u s)
  | and _ _ u v | or _ _ u v | iffB _ _ u v | imp _ _ u v =>
    exact Nat.add_le_add_right (Nat.add_le_add (u s) (v s)) 2
  | all a p u =>
    refine Nat.succ_le_succ (Nat.add_le_add ?_ (Nat.mul_le_mul_left 2 (h.span a)))
    refine (every_bound (fun i : Fin (a.size d) => p.run d (i.val::s)) (List.finRange _)
      _ (fun i => u _)).trans ?_
    rw [List.length_finRange]
    exact loop_mono (h.span a) le_rfl
  | ex a p u =>
    refine Nat.succ_le_succ (Nat.add_le_add ?_ (Nat.mul_le_mul_left 2 (h.span a)))
    refine (some_bound (fun i : Fin (a.size d) => p.run d (i.val::s)) (List.finRange _)
      _ (fun i => u _)).trans ?_
    rw [List.length_finRange]
    exact loop_mono (h.span a) le_rfl

#print axioms Term.range
#print axioms Form.cost

end Study003.Bounded
