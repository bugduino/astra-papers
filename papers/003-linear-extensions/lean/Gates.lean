import Study003Checks
import Mathlib.Data.Fintype.Pi

/-!
Study 003, Section 2. Truth values are Booleans. A row is satisfied when
exactly one entry is true, counting repeated literals with multiplicity.
The code checks the displayed gate rows and their unique extensions.
-/

namespace Study003.Gates

def ones : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + ones bs

abbrev row (bs : List Bool) : Prop := ones bs = 1

theorem pin : ∀ a : Bool, row [a] ↔ a = true := by decide

theorem negation : ∀ a z : Bool, row [a,z] ↔ z = !a := by decide

theorem unused : ∀ a : Bool, row [a,!a] := by decide

theorem copy : ∀ a b : Bool, row [a,!b] ↔ b = a := by decide

theorem split_four : ∀ a b c d w : Bool,
    row [a,b,w] ∧ row [!w,c,d] ↔
      row [a,b,c,d] ∧ w = !(a || b) := by decide

theorem split_unique (a b c d : Bool) :
    (∃! w : Bool, row [a,b,w] ∧ row [!w,c,d]) ↔ row [a,b,c,d] := by
  constructor
  · rintro ⟨w, hw, _⟩
    exact ((split_four a b c d w).mp hw).1
  · intro h
    exact ⟨!(a || b), (split_four ..).mpr ⟨h, rfl⟩,
      fun w hw => ((split_four a b c d w).mp hw).2⟩

abbrev andRows (a b z y00 y01 y10 y11 : Bool) : Prop :=
  row [y00,y01,y10,y11] ∧ row [!z,y11] ∧ row [!a,y10,y11] ∧ row [!b,y01,y11]

theorem and_rows : ∀ a b z y00 y01 y10 y11 : Bool,
    andRows a b z y00 y01 y10 y11 ↔
    z = (a && b) ∧ y00 = (!a && !b) ∧ y01 = (!a && b) ∧
    y10 = (a && !b) ∧ y11 = (a && b) := by decide

/-- All fresh bits of a normalized AND gate, including the output and split bit. -/
structure AndWitness where
  z : Bool
  y00 : Bool
  y01 : Bool
  y10 : Bool
  y11 : Bool
  w : Bool

def andCanonical (a b : Bool) : AndWitness :=
  ⟨a && b, !a && !b, !a && b, a && !b, a && b, a⟩

def andNormalized (a b : Bool) (t : AndWitness) : Prop :=
  (row [t.y00,t.y01,t.w] ∧ row [!t.w,t.y10,t.y11]) ∧
  row [!t.z,t.y11] ∧ row [!a,t.y10,t.y11] ∧ row [!b,t.y01,t.y11]

/-- Every variable of this gate is fixed by its two inputs. -/
theorem and_normalized (a b : Bool) (t : AndWitness) :
    andNormalized a b t ↔ t = andCanonical a b := by
  obtain ⟨z,y00,y01,y10,y11,w⟩ := t
  simp only [andNormalized, split_four, andCanonical, AndWitness.mk.injEq]
  constructor
  · rintro ⟨⟨h,hw⟩,hrest⟩
    have H := (and_rows a b z y00 y01 y10 y11).mp ⟨h,hrest⟩
    refine ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2, ?_⟩
    rw [hw,H.2.1,H.2.2.1]
    cases a <;> cases b <;> rfl
  · rintro ⟨hz,h00,h01,h10,h11,hw⟩
    have H := (and_rows a b z y00 y01 y10 y11).mpr ⟨hz,h00,h01,h10,h11⟩
    refine ⟨⟨H.1, ?_⟩,H.2⟩
    rw [hw,h00,h01]
    cases a <;> cases b <;> rfl

theorem and_unique (a b : Bool) : ∃! t, andNormalized a b t :=
  ⟨andCanonical a b, (and_normalized ..).mpr rfl, fun _ => (and_normalized ..).mp⟩

/-- The first copy has value x. Every subsequent copy is connected to its
predecessor by the exact-one row [previous, !current]. -/
def chain : Bool → List Bool → Prop
  | _, [] => True
  | x, y :: rest => row [x,!y] ∧ chain y rest

theorem chain_iff (x : Bool) (rest : List Bool) :
    chain x rest ↔ rest = List.replicate rest.length x := by
  induction rest generalizing x with
  | nil => simp [chain]
  | cons y ys ih =>
    simp only [chain, copy, ih, List.length_cons, List.replicate_succ, List.cons.injEq]
    constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩

theorem chain_unique (x : Bool) (n : ℕ) :
    ∃! rest : List Bool, rest.length = n ∧ chain x rest := by
  refine ⟨List.replicate n x, ?_, ?_⟩
  · simp [chain_iff]
  · rintro rest ⟨hn,hc⟩
    exact hn ▸ (chain_iff x rest).mp hc

/-! ## Acyclic circuits with unrestricted reuse of earlier wires

An environment holds all wires computed so far. A new gate reads any existing
indices, including the same index twice, and prepends its output as index 0.
Each gate's local witness occupies its own slot in the trace. -/

abbrev Env (n : ℕ) := Fin n → Bool

def push {n : ℕ} (a : Bool) (ρ : Env n) : Env (n+1) :=
  Fin.cons (α := fun _ => Bool) a ρ

inductive Op (n : ℕ) where
  | const (a : Bool)
  | neg (i : Fin n)
  | conj (i j : Fin n)

namespace Op

variable {n : ℕ}

def eval (g : Op n) (ρ : Env n) : Bool :=
  match g with
  | .const a => a
  | .neg i => !ρ i
  | .conj i j => ρ i && ρ j

def Witness : Op n → Type
  | .const _ | .neg _ => Bool
  | .conj _ _ => AndWitness

def out : (g : Op n) → g.Witness → Bool
  | .const _, z => z
  | .neg _, z => z
  | .conj _ _, t => t.z

def canonical : (g : Op n) → Env n → g.Witness
  | .const a, _ => a
  | .neg i, ρ => !ρ i
  | .conj i j, ρ => andCanonical (ρ i) (ρ j)

def valid : (g : Op n) → Env n → g.Witness → Prop
  | .const a, _, z => row [if a then z else !z]
  | .neg i, ρ, z => row [ρ i,z]
  | .conj i j, ρ, t => andNormalized (ρ i) (ρ j) t

theorem out_canonical (g : Op n) (ρ : Env n) :
    g.out (g.canonical ρ) = g.eval ρ := by
  cases g <;> rfl

theorem valid_iff (g : Op n) (ρ : Env n) (t : g.Witness) :
    g.valid ρ t ↔ t = g.canonical ρ := by
  cases g with
  | const a =>
    change Bool at t
    change row [if a then t else !t] ↔ t = a
    cases a <;> cases t <;> decide
  | neg i => exact negation (ρ i) t
  | conj i j => exact and_normalized (ρ i) (ρ j) t

end Op

inductive Circuit : ℕ → ℕ → Type where
  | done {n : ℕ} : Circuit n n
  | step {n m : ℕ} (g : Op n) (tail : Circuit (n+1) m) : Circuit n m

namespace Circuit

variable {n m : ℕ}

/-- Unconstrained circuit evaluation. -/
def eval : {n m : ℕ} → Circuit n m → Env n → Env m
  | _, _, .done, ρ => ρ
  | _, _, .step g tail, ρ => tail.eval (push (g.eval ρ) ρ)

/-- A trace gives values to exactly the gate outputs and fresh auxiliary bits. -/
def Trace : {n m : ℕ} → Circuit n m → Type
  | _, _, .done => Unit
  | _, _, .step g tail => g.Witness × tail.Trace

def canonical : {n m : ℕ} → (p : Circuit n m) → Env n → p.Trace
  | _, _, .done, _ => ()
  | _, _, .step g tail, ρ =>
    (g.canonical ρ, tail.canonical (push (g.eval ρ) ρ))

/-- Read the computed wires from any proposed trace, even an invalid one. -/
def wires : {n m : ℕ} → (p : Circuit n m) → Env n → p.Trace → Env m
  | _, _, .done, ρ, _ => ρ
  | _, _, .step g tail, ρ, t =>
    tail.wires (push (g.out t.1) ρ) t.2

/-- The gate constraints use previously *assigned* output bits. -/
def valid : {n m : ℕ} → (p : Circuit n m) → Env n → p.Trace → Prop
  | _, _, .done, _, _ => True
  | _, _, .step g tail, ρ, t =>
    g.valid ρ t.1 ∧ tail.valid (push (g.out t.1) ρ) t.2

theorem valid_iff (p : Circuit n m) (ρ : Env n) (t : p.Trace) :
    p.valid ρ t ↔ t = p.canonical ρ := by
  induction p with
  | done =>
    change Unit at t
    cases t
    exact iff_of_true trivial rfl
  | step g tail ih =>
    change g.Witness × tail.Trace at t
    obtain ⟨x, xs⟩ := t
    simp only [valid, canonical, Op.valid_iff, ih]
    constructor
    · rintro ⟨rfl, h⟩
      rw [Op.out_canonical] at h
      rw [h]
    · intro h
      cases h
      rw [Op.out_canonical]
      exact ⟨rfl,rfl⟩

theorem wires_canonical (p : Circuit n m) (ρ : Env n) :
    p.wires ρ (p.canonical ρ) = p.eval ρ := by
  induction p with
  | done => rfl
  | step g tail ih => simp only [wires, canonical, Op.out_canonical, eval, ih]

theorem unique (p : Circuit n m) (ρ : Env n) : ∃! t, p.valid ρ t :=
  ⟨p.canonical ρ, (p.valid_iff ρ _).mpr rfl, fun _ => (p.valid_iff ρ _).mp⟩

/-- Any wire may be pinned as the accepting output. -/
def accepts (p : Circuit n m) (ρ : Env n) (i : Fin m) (t : p.Trace) : Prop :=
  p.valid ρ t ∧ row [p.wires ρ t i]

theorem accepts_iff (p : Circuit n m) (ρ : Env n) (i : Fin m) (t : p.Trace) :
    p.accepts ρ i t ↔ t = p.canonical ρ ∧ p.eval ρ i = true := by
  rw [accepts, valid_iff, pin]
  constructor <;> rintro ⟨rfl,h⟩ <;> refine ⟨rfl, ?_⟩ <;> simpa only [wires_canonical] using h

theorem accepting_unique (p : Circuit n m) (ρ : Env n) (i : Fin m) :
    (∃! t, p.accepts ρ i t) ↔ p.eval ρ i = true := by
  constructor
  · rintro ⟨t,ht,_⟩
    exact ((p.accepts_iff ρ i t).mp ht).2
  · intro h
    exact ⟨p.canonical ρ, (p.accepts_iff ρ i _).mpr ⟨rfl,h⟩,
      fun t ht => ((p.accepts_iff ρ i t).mp ht).1⟩

theorem rejecting_none (p : Circuit n m) (ρ : Env n) (i : Fin m)
    (h : p.eval ρ i = false) : ¬∃ t, p.accepts ρ i t := by
  rintro ⟨t,ht⟩
  have he := ((p.accepts_iff ρ i t).mp ht).2
  rw [h] at he
  cases he

abbrev Accepted (p : Circuit n m) (i : Fin m) :=
  {ρ : Env n // p.eval ρ i = true}

abbrev Extended (p : Circuit n m) (i : Fin m) :=
  {x : Env n × p.Trace // p.accepts x.1 i x.2}

/-- Projection to the original input is a bijection on satisfying assignments. -/
def extensionEquiv (p : Circuit n m) (i : Fin m) : p.Accepted i ≃ p.Extended i where
  toFun ρ := ⟨(ρ.val, p.canonical ρ.val), (p.accepts_iff ρ.val i _).mpr ⟨rfl,ρ.property⟩⟩
  invFun x := ⟨x.val.1, ((p.accepts_iff x.val.1 i x.val.2).mp x.property).2⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ((p.accepts_iff x.val.1 i x.val.2).mp x.property).1.symm

instance extendedFintype (p : Circuit n m) (i : Fin m) : Fintype (p.Extended i) :=
  Fintype.ofEquiv (p.Accepted i) (p.extensionEquiv i)

def sign (b : Bool) : ℤ := if b then -1 else 1

/-- All input bits are retained, even ones unused by the circuit. -/
theorem signed_sum (p : Circuit n m) (i : Fin m) (s : Fin n) :
    (∑ ρ : p.Accepted i, sign (ρ.val s)) =
    ∑ x : p.Extended i, sign (x.val.1 s) :=
  Fintype.sum_equiv (p.extensionEquiv i) _ _ (fun _ => rfl)

end Circuit

/-! ## Ordinary clauses -/

/-- The binary clause against a double true occurrence. -/
def exclusion (a b : Bool) : Prop := a = true → b ≠ true

theorem exclusion_iff : ∀ a b : Bool, (a = true → b ≠ true) ↔ (!a || !b) = true := by decide

/-- The first conjunct is the main disjunction. The second conjunct checks
every pair of positions, including repeated occurrences of a literal. -/
def ordinary (xs : List Bool) : Prop := true ∈ xs ∧ xs.Pairwise exclusion

private theorem ones_count (xs : List Bool) : ones xs = xs.count true := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [ones, List.count_cons, ih, Nat.add_comm]

private theorem pairwise_iff (xs : List Bool) : xs.Pairwise exclusion ↔ ones xs ≤ 1 := by
  induction xs with
  | nil => simp [ones]
  | cons b xs ih =>
    rw [List.pairwise_cons, ih, ones]
    cases b with
    | false => simp [exclusion]
    | true =>
      have he : (∀ y ∈ xs, exclusion true y) ↔ true ∉ xs := by
        constructor
        · exact fun h hh => h true hh rfl rfl
        · rintro h y hy _ rfl
          exact h hy
      rw [he, ← List.count_eq_zero, ← ones_count, Bool.toNat_true]
      omega

theorem ordinary_iff (xs : List Bool) : ordinary xs ↔ row xs := by
  have he : true ∈ xs ↔ ones xs ≠ 0 := by
    rw [ones_count, Ne, List.count_eq_zero]
    simp
  rw [ordinary, pairwise_iff, he, row]
  omega

/-! ## Simultaneous occurrence splitting

Variable i occurs d(i)+1 times, so there is always a designated copy.
The predicate P may test any signed literals at any of the copy indices.
Before splitting, P reads the common value at all occurrences. -/

namespace Copies

variable {ι : Type} {d : ι → ℕ}

abbrev Values (d : ι → ℕ) := (i : ι) → Fin (d i + 1) → Bool

def repeatBits (d : ι → ℕ) (ρ : ι → Bool) : Values d := fun i _ => ρ i

def linked (x : Values d) : Prop :=
  ∀ i (k : Fin (d i)), row [x i k.castSucc, !x i k.succ]

theorem linked_iff (x : Values d) :
    linked x ↔ x = repeatBits d (fun i => x i 0) := by
  constructor
  · intro h
    funext i j
    change x i j = x i 0
    induction j using Fin.induction with
    | zero => rfl
    | succ k ih => exact ((copy ..).mp (h i k)).trans ih
  · intro h i k
    apply (copy ..).mpr
    exact (congrFun (congrFun h i) k.succ).trans (congrFun (congrFun h i) k.castSucc).symm

abbrev Original (P : Values d → Prop) :=
  {ρ : ι → Bool // P (repeatBits d ρ)}

abbrev Split (P : Values d → Prop) :=
  {x : Values d // linked x ∧ P x}

/-- All copy chains may be introduced at once. -/
def splitEquiv (P : Values d → Prop) : Original P ≃ Split P where
  toFun ρ := ⟨repeatBits d ρ.val, (linked_iff _).mpr rfl, ρ.property⟩
  invFun x := ⟨fun i => x.val i 0, ((linked_iff _).mp x.property.1) ▸ x.property.2⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext ((linked_iff _).mp x.property.1).symm

open scoped Classical in
theorem signed_sum [Fintype ι] (P : Values d → Prop) (s : ι) (k : Fin (d s + 1)) :
    (∑ ρ : Original P, Circuit.sign (ρ.val s)) =
      ∑ x : Split P, Circuit.sign (x.val s k) :=
  Fintype.sum_equiv (splitEquiv P) _ _ (fun _ => rfl)

end Copies

#print axioms Study003.Gates.Copies.linked_iff
#print axioms Study003.Gates.Copies.signed_sum
#print axioms Study003.Gates.Circuit.signed_sum
#print axioms Study003.Gates.exclusion_iff
#print axioms Study003.Gates.ordinary_iff
#print axioms Study003.Gates.Op.valid_iff
#print axioms Study003.Gates.Circuit.unique
#print axioms Study003.Gates.Circuit.accepts_iff
#print axioms Study003.Gates.Circuit.accepting_unique
#print axioms Study003.Gates.Circuit.rejecting_none
#print axioms Study003.Gates.pin
#print axioms Study003.Gates.negation
#print axioms Study003.Gates.unused
#print axioms Study003.Gates.copy
#print axioms Study003.Gates.split_four
#print axioms Study003.Gates.split_unique
#print axioms Study003.Gates.and_rows
#print axioms Study003.Gates.and_normalized
#print axioms Study003.Gates.and_unique
#print axioms Study003.Gates.chain_unique

end Study003.Gates
