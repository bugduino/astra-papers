import Cells021
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option

open scoped Classical
open Finset

/-!
# Binary affine systems as traces and a finite family of pinned cells

Each equation contributes one affine factor. Expanding a product of u factors
uses the same feature indices for every system, including shorter systems.
A missing factor contributes the constant one. Repeated variables are allowed.

A cell records a subset and the labels on the coordinates fixed in that subset.
Only the pins enter the cost of grouping cells in the rank estimate.
-/
namespace Features021
noncomputable section

abbrev Label (B : Type) := B → ZMod 2
abbrev Point (E B : Type) := E → Label B
abbrev Index (E B : Type) (u : ℕ) := Fin u → Option (E × B)

variable {E B J : Type} {u : ℕ}

private def bit (x : Point E B) : Option (E × B) → ZMod 2
  | none => 1
  | some (e, b) => x e b

/-- Each slot contributes either a bit or the constant one. -/
def features (u : ℕ) (x : Point E B) (t : Index E B u) : ZMod 2 :=
  ∏ i, bit x (t i)

private def factor (w : Point E B) (r : ZMod 2) : Option (E × B) → ZMod 2
  | none => 1 - r
  | some (e, b) => w e b

private theorem product_one (q : Fin u → ZMod 2) :
    (∏ i, q i) = 1 ↔ ∀ i, q i = 1 := by
  constructor
  · intro h i
    have ne : q i ≠ 0 := by
      intro hi
      exact one_ne_zero (h.symm.trans (prod_eq_zero (mem_univ i) hi))
    have b := ZMod.val_lt (q i)
    have hc := ZMod.natCast_zmod_val (q i)
    have : (q i).val = 0 ∨ (q i).val = 1 := by omega
    rcases this with z|o
    · rw [z, Nat.cast_zero] at hc
      exact (ne hc.symm).elim
    · rw [o, Nat.cast_one] at hc
      exact hc.symm
  · exact fun h => prod_eq_one (fun i _ => h i)

variable [Fintype E] [Fintype B]

theorem index_card (E B : Type) [Fintype E] [Fintype B] (u : ℕ) :
    Fintype.card (Index E B u) = (1 + Fintype.card E * Fintype.card B)^u := by
  simp only [Index, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fin, Nat.add_comm _ 1]

/-- Points in A satisfying every selected equation. The equation index type
itself need not be finite. -/
def solutions (A : Finset (Point E B)) (S : Finset J)
    (w : J → Point E B) (r : J → ZMod 2) :=
  A.filter fun x => ∀ j ∈ S, (∑ e, ∑ b, w j e b * x e b) = r j

private theorem factor_test (x w : Point E B) (r : ZMod 2) :
    (∑ a, factor w r a * bit x a) = 1 ↔ (∑ e, ∑ b, w e b * x e b) = r := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [factor, bit, mul_one]
  constructor
  · intro h
    exact add_left_cancel (h.trans (sub_add_cancel 1 r).symm)
  · intro h
    rw [h, sub_add_cancel]

/-- Every system of at most u binary affine equations is a trace in one fixed
feature space. The coefficients depend on the equations and work for every A. -/
theorem affineTrace (S : Finset J) (small : S.card ≤ u) (w : J → Point E B)
    (r : J → ZMod 2) :
    ∃ c : Index E B u → ZMod 2, ∀ A : Finset (Point E B),
      solutions A S w r = Cells021.trace (features u) A c := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card (Fin u) by
      simpa only [Fintype.card_coe, Fintype.card_fin] using small)
  let pad : Fin u → Option ↥S := Function.extend f some (fun _ => none)
  have pick (j : ↥S) : pad (f j) = some j :=
    f.injective.extend_apply some (fun _ => none) j
  let W : Option ↥S → Point E B := fun a => a.elim 0 (fun j => w j.val)
  let R : Option ↥S → ZMod 2 := fun a => a.elim 0 (fun j => r j.val)
  let F (i : Fin u) := factor (W (pad i)) (R (pad i))
  refine ⟨fun t => ∏ i, F i (t i), ?_⟩
  intro A
  ext x
  simp only [solutions, Cells021.trace, mem_filter]
  apply and_congr_right
  intro _
  have expand : (∑ t : Index E B u, (∏ i, F i (t i)) * features u x t) =
      ∏ i, ∑ a, F i a * bit x a := by
    rw [Fintype.prod_sum (κ := fun _ => Option (E × B)) (fun i a => F i a * bit x a)]
    simp only [prod_mul_distrib, features]
  rw [expand, product_one]
  constructor
  · intro h i
    apply (factor_test x (W (pad i)) (R (pad i))).mpr
    cases pad i with
    | none => simp [W, R]
    | some j => exact h j.val j.property
  · intro h j hj
    let a : ↥S := ⟨j, hj⟩
    have e := (factor_test x (W (pad (f a))) (R (pad (f a)))).mp (h (f a))
    rw [pick] at e
    exact e

/-- The trace guarantee transfers to every nonempty affine system slice. -/
theorem affineMass (A : Finset (Point E B)) (δ : ℝ)
    (large : ∀ c : Index E B u → ZMod 2, (Cells021.trace (features u) A c).Nonempty →
      (A.card : ℝ) ≤ δ * (Cells021.trace (features u) A c).card)
    (S : Finset J) (small : S.card ≤ u)
    (w : J → Point E B) (r : J → ZMod 2)
    (ne : (solutions A S w r).Nonempty) :
    (A.card : ℝ) ≤ δ * (solutions A S w r).card := by
  obtain ⟨c, eq⟩ := affineTrace S small w r
  rw [eq] at ne ⊢
  exact large c ne

/-- A pin records positions and only their labels. -/
abbrev Pin (E B : Type) (d : ℕ) :=
  Σ s : {s : Finset E // s.card ≤ d}, ↥s.val → Label B

/-- Charging all position sets and at most d labels per set. -/
theorem pin_card (E B : Type) [Fintype E] [Fintype B] (d : ℕ) :
    Fintype.card (Pin E B d) ≤ 2 ^ Fintype.card E * Fintype.card (Label B) ^ d := by
  let P := {s : Finset E // s.card ≤ d}
  have bound : Fintype.card P ≤ 2 ^ Fintype.card E := by
    rw [← Fintype.card_finset]
    exact Fintype.card_subtype_le _
  unfold Pin
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _s : P, Fintype.card (Label B) ^ d := by
      apply sum_le_sum
      intro s _
      rw [Fintype.card_fun, Fintype.card_coe]
      exact Nat.pow_le_pow_right Fintype.card_pos s.property
    _ = Fintype.card P * Fintype.card (Label B) ^ d := by
      rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ bound

/-- All the local hypotheses on a cell, including the uniform trace estimate. -/
def Good (u d H : ℕ) (p δ : ℝ) (A : Finset (Point E B)) (g : Pin E B d) : Prop :=
  A.Nonempty ∧
  (∀ x ∈ A, ∀ e : ↥g.1.val, x e.val = g.2 e) ∧
  (H : ℝ) ≤ 2 * p^d * A.card ∧
  (∀ I : Finset E, Disjoint g.1.val I → ∀ z : Point E B,
    p ^ I.card * (Cells021.atom A I z).card ≤ 2 * (A.card : ℝ)) ∧
  ∀ c : Index E B u → ZMod 2, (Cells021.trace (features u) A c).Nonempty →
    (A.card : ℝ) ≤ δ * (Cells021.trace (features u) A c).card

/-- The finite index type of all good cells at the specified parameters. -/
abbrev Cell (E B : Type) [Fintype E] [Fintype B] (u d H : ℕ) (p δ : ℝ) :=
  {ag : Finset (Point E B) × Pin E B d // Good u d H p δ ag.1 ag.2}

variable {d H : ℕ} {p δ : ℝ}

def points (i : Cell E B u d H p δ) : Finset (Point E B) := i.val.1
def pins (i : Cell E B u d H p δ) : Pin E B d := i.val.2

theorem cellGood (i : Cell E B u d H p δ) : Good u d H p δ (points i) (pins i) :=
  i.property

/-- A nonempty affine slice takes at least a 1/δ fraction of a cell. -/
theorem cellMass (i : Cell E B u d H p δ) (S : Finset J) (small : S.card ≤ u)
    (w : J → Point E B) (r : J → ZMod 2)
    (ne : (solutions (points i) S w r).Nonempty) :
    ((points i).card : ℝ) ≤ δ * (solutions (points i) S w r).card :=
  affineMass (points i) δ (cellGood i).2.2.2.2 S small w r ne

/-- The extraction premise used by the rectangular rank bound, with the
feature count written entirely in terms of the two alphabets and u. -/
theorem extract (E B : Type) [Fintype E] [Fintype B]
    (u d H : ℕ) (p δ : ℝ)
    (hp : 1 ≤ p) (hL : p ≤ Fintype.card (Label B)) (hδ : 0 < δ)
    (budget : 2 * ((1 + (Fintype.card E : ℝ) * Fintype.card B)^u) ≤ δ)
    (size : (Fintype.card (Label B) : ℝ) ^ Fintype.card E <
      ((Fintype.card (Label B) : ℝ) / p)^(d+1) * H) :
    ∀ U : Finset (Point E B), H ≤ U.card →
      ∃ i : Cell E B u d H p δ, (points i).Nonempty ∧ points i ⊆ U := by
  intro U hU
  have b : 2 * (Fintype.card (Index E B u) : ℝ) ≤ δ := by
    rw [index_card]
    push_cast
    exact budget
  obtain ⟨A, sub, ne, S, z, hs, fixed, big, outside, mass⟩ :=
    Cells021.extractCell (features u) d H p δ hp hL hδ b size U hU
  let g : Pin E B d := ⟨⟨S, hs⟩, fun e => z e.val⟩
  have good : Good u d H p δ A g :=
    ⟨ne, fun x hx e => fixed x hx e.val e.property, big, outside, mass⟩
  exact ⟨⟨⟨A, g⟩, good⟩, ne, sub⟩
end
end Features021
