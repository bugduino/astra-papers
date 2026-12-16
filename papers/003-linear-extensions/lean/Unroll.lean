import Normalize

/-!
Clocked Boolean verifiers and their compilation. The input instance may
be built into constants of the initial or transition circuit. One clock
tick evaluates the transition and selects the next register values.
Circuit sizes below count generated gates, not Turing-machine steps.
-/
namespace Study003.Compiler
open Gates Link
variable {n m k l : ℕ}

def join : {n m : ℕ} → Circuit n m → Circuit m k → Circuit n k
  | _,_,.done, q => q
  | _,_,.step g p,q => .step g (join p q)

theorem join_eval (p : Circuit n m) (q : Circuit m k) (x : Env n) :
    (join p q).eval x = q.eval (p.eval x) := by
  induction p with
  | done => rfl
  | step g p ih => exact ih q _

/-- Renumber input wires, retaining every previously computed value. -/
def rename (r : Fin n → Fin k) : Op n → Op k
  | .const a => .const a
  | .neg i => .neg (r i)
  | .conj i j => .conj (r i) (r j)

theorem rename_eval (r : Fin n → Fin k) (g : Op n) (x : Env k) :
    (rename r g).eval x = g.eval (x ∘ r) := by
  cases g <;> rfl

/-- Branch on the index directly. Using a full induction over all
smaller indices inside a chain of lookup closures is needlessly costly. -/
def lookup {V : Type} (a : V) (r : Fin n → V) : Fin (n+1) → V
  | ⟨0,_⟩ => a
  | ⟨i+1,h⟩ => r ⟨i,Nat.lt_of_succ_lt_succ h⟩

theorem lookup_eq {V : Type} (a : V) (r : Fin n → V) :
    lookup a r = Fin.cons (α := fun _ => V) a r := by
  funext i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> rfl

def shift (r : Fin n → Fin k) : Fin (n+1) → Fin (k+1) :=
  lookup 0 (Fin.succ ∘ r)

theorem shift_eval (r : Fin n → Fin k) (b : Bool) (x : Env k) :
    push b x ∘ shift r = push b (x ∘ r) := by
  funext i
  cases i using Fin.cases <;> simp [shift, lookup_eq, push]

structure Plan (n m : ℕ) where
  width : ℕ
  circuit : Circuit n width
  read : Fin m → Fin width

def Plan.eval (p : Plan n m) (x : Env n) : Env m := p.circuit.eval x ∘ p.read

def embed : {n m k : ℕ} → Circuit n m → (Fin n → Fin k) → Plan k m
  | _,_,_,.done, r => ⟨_, .done, r⟩
  | _,_,_,.step g p, r =>
    let q := embed p (shift r)
    ⟨q.width, .step (rename r g) q.circuit, q.read⟩

theorem embed_eval (p : Circuit n m) (r : Fin n → Fin k) (x : Env k) :
    (embed p r).eval x = p.eval (x ∘ r) := by
  induction p generalizing k with
  | done => rfl
  | step g p ih =>
    change (embed p (shift r)).eval (push ((rename r g).eval x) x) = _
    rw [ih, shift_eval, rename_eval, Circuit.eval]

theorem embed_width (p : Circuit n m) (r : Fin n → Fin k) :
    (embed p r).width + n = k + m := by
  induction p generalizing k with
  | done => rfl
  | step g p ih =>
    change (embed p (shift r)).width + _ = _
    specialize ih (shift r)
    omega

def Plan.thenDo (p : Plan n m) (q : Plan m k) : Plan n k :=
  let t := embed q.circuit p.read
  ⟨t.width, join p.circuit t.circuit,t.read ∘ q.read⟩

theorem Plan.then_eval (p : Plan n m) (q : Plan m k) (x : Env n) :
    (p.thenDo q).eval x = q.eval (p.eval x) := by
  funext i
  change (join _ _).eval x ((embed q.circuit p.read).read (q.read i)) = _
  rw [join_eval]
  exact congrFun (embed_eval q.circuit p.read (p.circuit.eval x)) (q.read i)

theorem Plan.then_width (p : Plan n m) (q : Plan m k) :
    (p.thenDo q).width + m = p.width + q.width := embed_width q.circuit p.read

def clock (initial : Plan n m) (step : Plan m m) : ℕ → Plan n m
  | 0 => initial
  | t+1 => (clock initial step t).thenDo step

theorem clock_eval (initial : Plan n m) (step : Plan m m) (t : ℕ) (x : Env n) :
    (clock initial step t).eval x = step.eval^[t] (initial.eval x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [clock, Plan.then_eval, ih, Function.iterate_succ_apply']

theorem width_ge (p : Circuit n m) : n ≤ m := by
  induction p with
  | done => exact le_rfl
  | step g p ih => omega

theorem clock_width (initial : Plan n m) (step : Plan m m) (t : ℕ) :
    (clock initial step t).width = initial.width + t * (step.width - m) := by
  induction t with
  | zero => simp [clock]
  | succ t ih =>
    rw [clock, Nat.succ_mul]
    have h := (clock initial step t).then_width step
    have := width_ge step.circuit
    omega


/-- The state consists of a fixed finite set of Boolean registers. The
witness register may have length zero. The designated register is read
after exactly ticks transitions. -/
structure Verifier where
  witnesses : ℕ
  registers : ℕ
  start : Plan witnesses registers
  step : Plan registers registers
  ticks : ℕ
  accept : Fin registers

namespace Verifier

def check (p : Verifier) (x : Env p.witnesses) : Bool :=
  p.step.eval^[p.ticks] (p.start.eval x) p.accept

def count (p : Verifier) := Fintype.card {x : Env p.witnesses // p.check x = true}

def unroll (p : Verifier) := clock p.start p.step p.ticks
def test (p : Verifier) := p.unroll.circuit
def index (p : Verifier) := p.unroll.read p.accept

theorem correct (p : Verifier) (x : Env p.witnesses) :
    p.test.eval x p.index = p.check x :=
  congrFun (clock_eval p.start p.step p.ticks x) p.accept

theorem count_eq (p : Verifier) :
    Fintype.card (p.test.Accepted p.index) = p.count := by
  apply Fintype.card_congr
  exact (Equiv.refl _).subtypeEquiv (fun x => by simp [correct])

/-- Exact number of gates emitted, allowing unrestricted fanout. -/
theorem gates (p : Verifier) :
    p.unroll.width - p.witnesses = p.start.width - p.witnesses +
      p.ticks * (p.step.width - p.registers) := by
  have := width_ge p.start.circuit
  rw [unroll,clock_width]
  omega

def Bounded (p : Verifier) (b : ℕ) : Prop :=
  p.start.width ≤ b ∧ p.step.width ≤ b ∧ p.ticks ≤ b

theorem gates_bound (p : Verifier) {b : ℕ} (h : p.Bounded b) :
    p.unroll.width - p.witnesses ≤ b + b*b ∧ p.witnesses ≤ b := by
  rw [gates]
  exact ⟨Nat.add_le_add (le_trans (Nat.sub_le ..) h.1)
    (Nat.mul_le_mul h.2.2 (le_trans (Nat.sub_le ..) h.2.1)),
    (width_ge p.start.circuit).trans h.1⟩

noncomputable section
open scoped Classical
variable (p q : Verifier)

abbrev Indices := Wires p.test q.test p.index q.index
def blocks := output p.test q.test p.index q.index
def designated := sign p.test q.test p.index q.index

/-- The gap is computed from all accepting witnesses, without an
assumption that a circuit for a counting difference has been given. -/
theorem gap_eq :
    gap (designated p q) (blocks p q) = (p.count : ℝ) - q.count := by
  unfold blocks designated
  rw [output_gap,p.count_eq,q.count_eq]

theorem bounded_occurrence : Normal (blocks p q) := output_normal _ _ _ _

def bound (b : ℕ) := 22*(b+b*b) + 6*b + 5

theorem polynomial_size {b : ℕ} (hp : p.Bounded b) (hq : q.Bounded b) :
    Fintype.card (Indices p q) ≤ 3 * bound b ∧ (blocks p q).length ≤ 4 * bound b := by
  have a := p.gates_bound hp
  have c := q.gates_bound hq
  have h := output_size p.test q.test p.index q.index
  unfold Indices blocks bound
  unfold budget at h
  omega

/-- One normalized family works for equality and strict positivity. -/
theorem reduction {b : ℕ} (hp : p.Bounded b) (hq : q.Bounded b) :
    Normal (blocks p q) ∧ Fintype.card (Indices p q) ≤ 3 * bound b ∧
    (blocks p q).length ≤ 4 * bound b ∧
    (gap (designated p q) (blocks p q) = 0 ↔ p.count = q.count) ∧
    (0 < gap (designated p q) (blocks p q) ↔ p.count > q.count) := by
  obtain ⟨a,c⟩ := polynomial_size p q hp hq
  refine ⟨bounded_occurrence p q,a,c,?_⟩
  rw [gap_eq, sub_eq_zero, sub_pos]
  norm_cast

#print axioms correct
#print axioms gates
#print axioms gap_eq
#print axioms polynomial_size
#print axioms reduction
end
end Verifier
end Study003.Compiler
