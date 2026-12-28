import Columns

/-! Mask and matching definitions. The product reference retains harmless
dummy coordinates on T, and arbitrary independent labels off the mask. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

abbrev Mark (V B : Type) := Finset V × (V → B)
def refWt (r : ℝ) (z : Mark V B) := ber r z.1 * (Fintype.card (V → B) : ℝ)⁻¹

def agrees (T : Finset V) (z : Mark V B) (y : V → B) := ∀ i ∈ z.1 \ T, y i = z.2 i

def Mask (r : ℝ) (P : Law (V → B)) (T : Finset V) :=
  ∃ K : Mark V B → (V → B) → ℝ, (∀ z y, 0 ≤ K z y) ∧ (∀ y, ∑ z, K z y = P.wt y) ∧
    (∀ z, ∑ y, K z y ≤ 2 * refWt r z) ∧ (∀ z y, 0 < K z y → agrees T z y)

def Post (N : ℕ) (r : ℝ) (P : Law (V → B)) (T U : Finset V) :=
  ∀ E ⊆ U, Disjoint E T → ∀ w : V → B, ∃ Q : Law (V → B), Fixed Q E w ∧
    (∀ y, Q.wt y ≤ (N:ℝ)^(6*(E.card+1)) * P.wt y) ∧ Mask r Q (T ∪ E)

structure MatchingOff (u : ℕ) (T : Finset V) (M : Finset (Finset V)) : Prop where
  ne : ∀ E ∈ M, E.Nonempty
  size : ∀ E ∈ M, E.card ≤ u
  off : ∀ E ∈ M, Disjoint E T
  disj : (↑M : Set (Finset V)).PairwiseDisjoint id

def Avoids (M : Finset (Finset V)) (w y : V → B) :=
  ∀ E ∈ M, ¬ (∀ i ∈ E, y i = w i)

def Weak (u k : ℕ) (a : ℝ) (P : Law (V → B)) (T : Finset V) :=
  ∀ M, MatchingOff u T M → k ≤ M.card → ∀ w : V → B,
    mass P.wt (Avoids M w) ≤ a^M.card

def given (P : Law (V → B)) (S : (V → B) → Prop) (h : 0 < mass P.wt S) : Law (V → B) :=
  ⟨restrict P.wt S, restrict_nn P.nn S, restrict_sum h⟩

/-- Well-defined part containing each retained word. A word with zero
measure may always be omitted. -/
structure Partition (u k t : ℕ) (a : ℝ) (P : Law (V → B)) (T U : Finset V)
    (keep : (V → B) → Prop) (part : (V → B) → (V → B) → Prop) : Prop where
  mem : ∀ y, keep y → part y y
  closed : ∀ y z, keep y → part y z → keep z ∧ part z = part y
  good : ∀ y, keep y → ∃ (S : Finset V) (h : 0 < mass P.wt (part y)),
    S.card ≤ t ∧ Fixed (given P (part y) h) (S ∩ U) y ∧
      Weak u k a (given P (part y) h) (T ∪ S)

def Partitioned (u k t : ℕ) (a p ε : ℝ) (P : Law (V → B)) (T D : Finset V) :=
  ∃ (keep : Finset V → (V → B) → Prop) (part : Finset V → (V → B) → (V → B) → Prop), (∀ U, Partition u k t a P T (U ∩ D) (keep U) (part U)) ∧
    1-ε ≤ ∑ U, ber p U * mass P.wt (keep U)

end Frag
