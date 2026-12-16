import Tape

/-!
Input families for the single-tape model. Time and witness length are fixed
polynomials in the instance length. The machine is fixed across all inputs.
The reduction theorem gives a common polynomial bound on the number of
normalized variables and rows. Its size bounds concern mathematical
objects, without a bit-cost analysis for generating encodings.
-/
namespace Study003.Tape
open Compiler Gates Link

/-- Natural polynomials built from constants, the variable, sums and products. -/
inductive Poly : (ℕ → ℕ) → Prop where
  | const (a : ℕ) : Poly (fun _ => a)
  | id : Poly (fun n => n)
  | add {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | mul {f g} : Poly f → Poly g → Poly (fun n => f n * g n)

/-- Initial tape 1^n 0 x y, with n = length x and the witness y of width w.
All negative and remaining positions are blank (false). -/
def load (x : List Bool) (w : ℕ) : Init w := fun z =>
  if z < 0 then .inl false else
  let i := z.toNat
  if i ≤ x.length then .inl (decide (i < x.length)) else
  let j := i - (x.length+1)
  if e : j < x.length then .inl (x[j]'e) else
  if h : j - x.length < w then .inr ⟨j - x.length,h⟩ else .inl false

theorem load_prefix (x : List Bool) (w i : ℕ) (h : i ≤ x.length) :
    load x w i = .inl (decide (i < x.length)) := by
  simp [load,h]

theorem load_input (x : List Bool) (w : ℕ) (i : Fin x.length) :
    load x w (x.length + 1 + i.val : ℕ) = .inl x[i.val] := by
  have hn : ¬ x.length + 1 + i.val ≤ x.length := by omega
  unfold load
  rw [if_neg (by omega), Int.toNat_natCast]
  simp [hn,i.isLt]

theorem load_witness (x : List Bool) (w : ℕ) (i : Fin w) :
    load x w (x.length + 1 + (x.length + i.val) : ℕ) = .inr i := by
  have hn : ¬ x.length + 1 + (x.length + i.val) ≤ x.length := by omega
  unfold load
  rw [if_neg (by omega), Int.toNat_natCast]
  simp [hn,i.isLt]

structure Family where
  states : ℕ
  machine : Machine states
  width : ℕ → ℕ
  ticks : ℕ → ℕ
  width_poly : Poly width
  ticks_poly : Poly ticks

namespace Family

variable (p q : Family)

/-- Count exactly the accepted strings of the prescribed witness length. -/
def accepted (x : List Bool) :=
  count p.machine (p.ticks x.length) (load x (p.width x.length))

def circuit (x : List Bool) :=
  verifier p.machine (p.ticks x.length) (load x (p.width x.length))

theorem accepted_eq (x : List Bool) : (p.circuit x).count = p.accepted x :=
  count_eq _ _ _

def resource (n : ℕ) := bound p.states (p.ticks n) (p.width n)

theorem resource_poly : Poly p.resource :=
  p.width_poly.add ((Poly.const p.states).add
    (((Poly.const 2).mul p.ticks_poly).add (.const 1)) |>.mul (.const _))

def size (n : ℕ) := Verifier.bound (p.resource n + q.resource n)

theorem size_poly : Poly (p.size q) := by
  have h := p.resource_poly.add q.resource_poly
  exact (((Poly.const 22).mul (h.add (h.mul h))).add ((Poly.const 6).mul h)).add (.const 5)

def signed (x : List Bool) : ℤ := (p.accepted x : ℤ) - q.accepted x

noncomputable section
open scoped Classical

abbrev Vars (x : List Bool) := Verifier.Indices (p.circuit x) (q.circuit x)

def rows (x : List Bool) := (p.circuit x).blocks (q.circuit x)

def selector (x : List Bool) := (p.circuit x).designated (q.circuit x)

theorem build (x : List Bool) :
    Normal (p.rows q x) ∧ Fintype.card (p.Vars q x) ≤ 3 * p.size q x.length ∧
    (p.rows q x).length ≤ 4 * p.size q x.length ∧
    gap (p.selector q x) (p.rows q x) = (p.signed q x : ℝ) := by
  have h := compile p.machine q.machine (q.ticks x.length)
    (load x (p.width x.length)) (load x (q.width x.length)) (p.ticks x.length)
  rw [signed,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact h

/-- A fixed pair of machines gives a single polynomial-size transformation,
simultaneously preserving ties and strict comparisons on every instance. -/
theorem tests :
    Poly (p.size q) ∧ ∀ x : List Bool,
      Normal (p.rows q x) ∧ Fintype.card (p.Vars q x) ≤ 3 * p.size q x.length ∧
      (p.rows q x).length ≤ 4 * p.size q x.length ∧
      (gap (p.selector q x) (p.rows q x) = 0 ↔ p.signed q x = 0) ∧
      (gap (p.selector q x) (p.rows q x) > 0 ↔ p.signed q x > 0) := by
  refine ⟨p.size_poly q,fun x => ?_⟩
  obtain ⟨hn,hv,hl,hg⟩ := p.build q x
  refine ⟨hn,hv,hl,?_⟩
  rw [hg]
  norm_cast

#print axioms circuit
#print axioms load_input
#print axioms load_witness
#print axioms build
#print axioms tests
end
end Family
end Study003.Tape
