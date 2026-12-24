import Products
import Codes
import Pins
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Definitions for the comparison problems. The closure is of the
entire sum and the weights need not extend to an efficient circuit. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R]

abbrev ArrayOn (R Q : Type) := (R → Q) → ℂ

def Arithmetic (s L : ℕ) (x : ArrayOn R Q) : Prop :=
  ∃ (ι : Type) (fi : Fintype ι) (p : ι → Poly (R × Q)),
    letI := fi
    Fintype.card ι ≤ L ∧ (∀ i, Costs s (p i)) ∧ ∀ z, x z = ∑ i, measured (p i) z

def Proper (S : Finset R) : Prop := S.Nonempty ∧ S ≠ univ

def Across [DecidableEq R] (S : Finset R) (x : ArrayOn R Q) : Prop :=
  ∃ l : ArrayOn ↥S Q, ∃ r : ArrayOn ↥Sᶜ Q,
    ∀ a, x a = l (readRows S a) * r (readRows Sᶜ a)

variable [DecidableEq R]

/-- At most K total products across arbitrary proper splits. -/
def Partitions (K : ℕ) (x : ArrayOn R Q) : Prop :=
  ∃ (ι : Type) (fi : Fintype ι) (p : ι → ArrayOn R Q),
    letI := fi
    Fintype.card ι ≤ K ∧ (∀ i, ∃ S : Finset R, Proper S ∧ Across S (p i)) ∧
    ∀ a, x a = ∑ i, p i a

/-- At most rank cap(S) for each proper split, with both orientations allowed.
The factorization into columns and rows is the definition of rank at most k. -/
def PerCut (cap : Finset R → ℕ) (x : ArrayOn R Q) : Prop :=
  ∃ p : ∀ S : Finset R, Fin (cap S) → ArrayOn R Q,
    (∀ S i, Across S (p S i)) ∧
    ∀ a, x a = ∑ S ∈ univ.filter Proper, ∑ i, p S i a

def Joined (s L : ℕ) (split : ArrayOn R Q → Prop) : Set (ArrayOn R Q) :=
  {z | ∃ x y, Arithmetic s L x ∧ split y ∧ z = x + y}

variable [Fintype Q] [DecidableEq Q] {r : ℕ}

/-- The squared, homogeneous version of the absolute overlap inequality
for all product weights, including zero, and all nonzero limits. -/
def ProjectedComparison (C : HalfCode R Q r) (I : Finset R)
    (s L K : ℕ) (ε : ℝ) : Prop :=
  ∀ (u : ↥I → Q → ℂ) (x : ArrayOn ↥Iᶜ Q),
    x ∈ closure (Joined s L (Partitions K)) →
    overlap (C.contract I (pure u)) x ^ 2 ≤
      ε * mass (C.contract I (pure u)) * mass x

/-- Exact, undecorated target of 539. A proposition awaiting proof. -/
def Goal539 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ t₀ h₀ : ℕ, 2 ≤ t₀ ∧
    ∀ (h : ℕ), h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    ∀ (C : HalfCode (Fin (2*r)) (Fin q) r) (t : ℕ) (I : Finset (Fin (2*r))),
       t₀ ≤ t → I.card + t = r →
       ProjectedComparison C I ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*t)⌋₊ ⌊(q : ℝ)^c⌋₊
         ((q : ℝ)^((-2*c) / Real.sqrt (Real.log (2*t))))

/-- The arithmetic-only estimate of 535. The rate is stronger here. -/
def Goal535 : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ t₀ h₀ : ℕ, 1 ≤ t₀ ∧
    ∀ (h : ℕ), h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    ∀ (C : HalfCode (Fin (2*r)) (Fin q) r) (t : ℕ) (I : Finset (Fin (2*r))),
       t₀ ≤ t → I.card + t = r →
       ∀ (u : ↥I → Fin q → ℂ) (x : ArrayOn ↥Iᶜ (Fin q)),
       x ∈ closure {z | Arithmetic ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*t)⌋₊ z} →
       overlap (C.contract I (pure u)) x ^ 2 ≤
       (q : ℝ)^(-c*t) * mass (C.contract I (pure u)) * mass x

def codeArray (C : HalfCode R Q r) (x : R → Q) : ℂ := if x ∈ C.words then 1 else 0

def HalfComparison (C : HalfCode R Q r) (s L : ℕ) (c ε : ℝ) : Prop :=
  let cap := fun S : Finset R =>
    ⌊(Fintype.card Q : ℝ) ^ (c * Real.sqrt (min S.card Sᶜ.card : ℕ))⌋₊
  ∀ y : ArrayOn R Q, y ∈ closure (Joined s L (PerCut cap)) →
    ‖cross (codeArray C) y‖^2 ≤ ε * mass (codeArray C) * mass y

/-- The step from mixed overlap to a norm lower bound for a scalar
transformation once the derivative expansion has been furnished. -/
theorem derivative_signal (C : HalfCode R Q r) {I : Finset R} (hi : I.card ≤ r)
    {s L K : ℕ} {ε : ℝ} (he : 0 ≤ ε) (hcomp : ProjectedComparison C I s L K ε)
    (u : ↥I → Q → ℂ) (z : ℂ) (x y : ArrayOn ↥Iᶜ Q)
    (hx : Arithmetic s L x) (hy : Partitions K y) :
    (1-ε) * ‖z‖^2 * ((Fintype.card Q : ℝ)^(r-I.card) * ∏ i, mass (u i)) ≤
      mass (z • C.contract I (pure u) - (x+y)) := by
  rw [← pure_mass, ← C.contract_mass hi]
  apply signal he
  apply (pow_le_pow_left₀ (norm_nonneg _) (cross_le _ _) 2).trans
  exact hcomp u (x+y) (subset_closure ⟨x,y,hx,hy,rfl⟩)

end Candidate
