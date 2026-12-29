import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Module
open scoped Classical

/-!
# Extraction of a cell with large traces

After fixing a high-weight atom, retain at least half its points while ensuring
that every binary linear test on the supplied features either never succeeds
or succeeds on a large fraction of the retained points.

The dimension proof below chooses an optimal subset instead of maintaining
a sequence of deletions. The interpretation of the features as multilinear
monomials and the numerical estimates for the chosen parameters are separate.
-/
namespace Cells021
noncomputable section

section Trimming
variable {X ι : Type*} [Fintype ι]

/-- Points of A on which a linear combination of features evaluates to one. -/
def trace (Φ : X → ι → ZMod 2) (A : Finset X) (c : ι → ZMod 2) : Finset X :=
  A.filter fun x => (∑ j, c j * Φ x j) = 1

private def linearTest (c : ι → ZMod 2) : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ j, c j * x j
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' t x := by simp [mul_sum, mul_left_comm]

private def space (Φ : X → ι → ZMod 2) (A : Finset X) :=
  Submodule.span (ZMod 2) (Φ '' (A : Set X))

private theorem zero_of_not_one {x : ZMod 2} (hx : x ≠ 1) : x = 0 := by
  have b := ZMod.val_lt x
  have h := ZMod.natCast_zmod_val x
  have : x.val = 0 ∨ x.val = 1 := by omega
  rcases this with z|o
  · rw [z, Nat.cast_zero] at h
    exact h.symm
  · rw [o, Nat.cast_one] at h
    exact (hx h.symm).elim

/-- Deleting all points in a nonempty trace strictly lowers the span dimension. -/
private theorem dim_drop (Φ : X → ι → ZMod 2) (A : Finset X) (c : ι → ZMod 2)
    (ht : (trace Φ A c).Nonempty) :
    finrank (ZMod 2) (space Φ (A \ trace Φ A c)) < finrank (ZMod 2) (space Φ A) := by
  have ker : space Φ (A \ trace Φ A c) ≤ LinearMap.ker (linearTest c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ha, he⟩ := mem_sdiff.mp hx
    apply LinearMap.mem_ker.mpr
    apply zero_of_not_one
    exact fun eq => he (mem_filter.mpr ⟨ha, eq⟩)
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne ?_ ?_
  · exact Submodule.span_mono (Set.image_mono (fun _ hx => (mem_sdiff.mp hx).1))
  · intro heq
    have h := le_of_eq heq.symm
    obtain ⟨x, hx⟩ := ht
    obtain ⟨ha, he⟩ := mem_filter.mp hx
    have mem : Φ x ∈ space Φ A := Submodule.subset_span ⟨x, ha, rfl⟩
    have z := LinearMap.mem_ker.mp (ker (h mem))
    exact one_ne_zero (he.symm.trans z)

/-- A finite family of features admits a single large subset with no small
nonempty trace. The lower bound even uses the initial cardinality. -/
theorem trim (Φ : X → ι → ZMod 2) (T : Finset X) (δ : ℝ)
    (hδ : 0 < δ) (budget : 2 * (Fintype.card ι : ℝ) ≤ δ) :
    ∃ A ⊆ T, (T.card : ℝ) ≤ 2 * A.card ∧
      ∀ c : ι → ZMod 2, (trace Φ A c).Nonempty →
        (T.card : ℝ) ≤ δ * (trace Φ A c).card := by
  let dim (A : Finset X) := finrank (ZMod 2) (space Φ A)
  let score (A : Finset X) : ℝ := δ * A.card - (T.card : ℝ) * dim A
  have ht : T ∈ T.powerset := mem_powerset.mpr (Subset.refl T)
  obtain ⟨A, ha, best⟩ := T.powerset.exists_max_image score ⟨T, ht⟩
  have sub := mem_powerset.mp ha
  refine ⟨A, sub, ?_, ?_⟩
  · have db : dim T ≤ Fintype.card ι := by
      simpa only [finrank_pi] using (space Φ T).finrank_le
    have bb : 2 * (dim T : ℝ) ≤ δ :=
      le_trans (by exact_mod_cast Nat.mul_le_mul_left 2 db) budget
    have cmp := best T ht
    unfold score at cmp
    apply le_of_mul_le_mul_left _ hδ
    have h₁ := mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg (α:=ℝ) T.card)
    have h₂ : (0 : ℝ) ≤ T.card * (dim A : ℝ) := by positivity
    linarith
  · intro c hc
    let B := A \ trace Φ A c
    have inc : B ⊆ T := sdiff_subset.trans sub
    have cmp := best B (mem_powerset.mpr inc)
    have drop : dim B + 1 ≤ dim A := dim_drop Φ A c hc
    have eq : B.card + (trace Φ A c).card = A.card :=
      card_sdiff_add_card_eq_card (filter_subset _ A)
    have e : (A.card : ℝ) = B.card + (trace Φ A c).card := by exact_mod_cast eq.symm
    have dr : (dim B : ℝ) + 1 ≤ dim A := by exact_mod_cast drop
    have h₁ := mul_le_mul_of_nonneg_left dr (Nat.cast_nonneg (α:=ℝ) T.card)
    unfold score at cmp
    rw [e] at cmp
    linarith

end Trimming

section Atoms
variable {E Λ : Type*} [Fintype E] [Fintype Λ]

/-- Points of U agreeing with z on the coordinates in S. -/
def atom (U : Finset (E → Λ)) (S : Finset E) (z : E → Λ) : Finset (E → Λ) :=
  U.filter fun x => ∀ e ∈ S, x e = z e

/-- An atom is at most as large as the full set of assignments on the free coordinates. -/
theorem atom_size (U : Finset (E → Λ)) (S : Finset E) (z : E → Λ) :
    (atom U S z).card ≤ (Fintype.card Λ) ^ (Fintype.card E - S.card) := by
  let f (x : E → Λ) (e : ↥(Sᶜ : Finset E)) := x e.val
  have inj : Set.InjOn f ↑(atom U S z) := by
    intro x hx y hy eq
    funext e
    by_cases h : e ∈ S
    · exact ((mem_filter.mp hx).2 e h).trans ((mem_filter.mp hy).2 e h).symm
    · exact congrFun eq ⟨e, mem_compl.mpr h⟩
  have h := card_le_card_of_injOn f (fun a _ => mem_univ (f a)) inj
  simpa only [card_univ, Fintype.card_fun, Fintype.card_coe, card_compl] using h

omit [Fintype Λ] in
/-- A maximizing atom has controlled conditional mass on disjoint coordinates. -/
private theorem outside (U : Finset (E → Λ)) (p : ℝ) (hp : 0 < p)
    (S : Finset E) (z : E → Λ)
    (best : ∀ I : Finset E, ∀ u : E → Λ,
      p ^ I.card * (atom U I u).card ≤ p ^ S.card * (atom U S z).card)
    (I : Finset E) (hI : Disjoint S I) (u : E → Λ) :
    p ^ I.card * (atom (atom U S z) I u).card ≤ ((atom U S z).card : ℝ) := by
  let q (e : E) := if e ∈ S then z e else u e
  have sub : atom (atom U S z) I u ⊆ atom U (S ∪ I) q := by
    intro x hx
    obtain ⟨ha, hi⟩ := mem_filter.mp hx
    obtain ⟨hu, hs⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hu, ?_⟩
    intro e he
    rcases mem_union.mp he with es|ei
    · simpa only [q, if_pos es] using hs e es
    · have h : e ∉ S := fun es => disjoint_left.mp hI es ei
      simpa only [q, if_neg h] using hi e ei
  apply le_of_mul_le_mul_left _ (pow_pos hp S.card)
  rw [← mul_assoc, ← pow_add, ← card_union_of_disjoint hI]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub))
    (pow_nonneg hp.le _)).trans (best (S ∪ I) q)

/-- Too many pinned coordinates would force the atom below the empty choice. -/
private theorem pin_budget (U : Finset (E → Λ)) (d H : ℕ) (p : ℝ)
    (hp : 1 ≤ p) (hL : p ≤ Fintype.card Λ)
    (size : (Fintype.card Λ : ℝ) ^ Fintype.card E <
      ((Fintype.card Λ : ℝ) / p)^(d+1) * H)
    (S : Finset E) (z : E → Λ)
    (large : (H : ℝ) ≤ p ^ S.card * (atom U S z).card) : S.card ≤ d := by
  let L : ℝ := Fintype.card Λ
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have o : 1 ≤ L / p := (le_div_iff₀ hp0).mpr (by simpa only [one_mul] using hL)
  have pl : 0 ≤ L := by unfold L; positivity
  by_contra! h
  have b : ((atom U S z).card : ℝ) ≤ L ^ (Fintype.card E - S.card) := by
    unfold L
    exact_mod_cast atom_size U S z
  apply (not_le_of_gt size)
  calc
    _ ≤ (L / p) ^ S.card * H :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o h) (by positivity)
    _ ≤ (L / p) ^ S.card * (p ^ S.card * (atom U S z).card) :=
      mul_le_mul_of_nonneg_left large (pow_nonneg (by linarith) _)
    _ = L ^ S.card * (atom U S z).card := by
      rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hp0.ne']
    _ ≤ L ^ S.card * L ^ (Fintype.card E - S.card) :=
      mul_le_mul_of_nonneg_left b (pow_nonneg pl _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (card_le_univ S)]

/-- Extract a pinned cell. The size, all atom bounds outside the pins, and all
nonempty trace bounds hold at the same time. Cardinalities in the inequalities
are cast to real numbers, and no rounding of probability thresholds is needed. -/
theorem extractCell [Nonempty Λ] {ι : Type*} [Fintype ι]
    (Φ : (E → Λ) → ι → ZMod 2) (d H : ℕ) (p δ : ℝ)
    (hp : 1 ≤ p) (hL : p ≤ Fintype.card Λ)
    (hδ : 0 < δ) (budget : 2 * (Fintype.card ι : ℝ) ≤ δ)
    (size : (Fintype.card Λ : ℝ) ^ Fintype.card E <
      ((Fintype.card Λ : ℝ) / p)^(d+1) * H)
    (U : Finset (E → Λ)) (hU : H ≤ U.card) :
    ∃ A ⊆ U, A.Nonempty ∧ ∃ (S : Finset E) (z : E → Λ),
      S.card ≤ d ∧ (∀ x ∈ A, ∀ e ∈ S, x e = z e) ∧
      (H : ℝ) ≤ 2 * p^d * A.card ∧
      (∀ I : Finset E, Disjoint S I → ∀ u : E → Λ,
        p ^ I.card * (atom A I u).card ≤ 2 * (A.card : ℝ)) ∧
      ∀ c : ι → ZMod 2, (trace Φ A c).Nonempty →
        (A.card : ℝ) ≤ δ * (trace Φ A c).card := by
  let score (P : Finset E × (E → Λ)) := p ^ P.1.card * (atom U P.1 P.2).card
  obtain ⟨⟨S, z⟩, _, opt⟩ := univ.exists_max_image score univ_nonempty
  have best : ∀ I : Finset E, ∀ u : E → Λ,
      p ^ I.card * (atom U I u).card ≤ p ^ S.card * (atom U S z).card :=
    fun I u => opt (I, u) (mem_univ _)
  have large : (H : ℝ) ≤ p ^ S.card * (atom U S z).card := by
    have e : atom U ∅ z = U := by simp [atom]
    have m := best ∅ z
    rw [e, card_empty, pow_zero, one_mul] at m
    exact (Nat.cast_le.mpr hU).trans m
  have pin := pin_budget U d H p hp hL size S z large
  obtain ⟨A, sub, half, big⟩ := trim Φ (atom U S z) δ hδ budget
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have ha : (H : ℝ) ≤ 2 * p^d * A.card := calc
    _ ≤ p ^ S.card * (atom U S z).card := large
    _ ≤ p ^ d * (2 * A.card) := mul_le_mul (pow_le_pow_right₀ hp pin) half
      (by positivity) (pow_nonneg hp0.le _)
    _ = _ := by ring
  have ne : A.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero] at ha
    have zH := le_antisymm ha (Nat.cast_nonneg H)
    rw [zH, mul_zero] at size
    exact (not_lt.mpr (by positivity)) size
  refine ⟨A, sub.trans (filter_subset _ U), ne, S, z, pin, ?_, ha, ?_, ?_⟩
  · exact fun _ hx => (mem_filter.mp (sub hx)).2
  · intro I hI u
    have inc : atom A I u ⊆ atom (atom U S z) I u := by
      intro x hx
      obtain ⟨h, e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨sub h, e⟩
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card inc))
      (pow_nonneg hp0.le _)).trans ((outside U p hp0 S z best I hI u).trans half)
  · exact fun c hc => (Nat.cast_le.mpr (card_le_card sub)).trans (big c hc)

end Atoms
end
end Cells021
