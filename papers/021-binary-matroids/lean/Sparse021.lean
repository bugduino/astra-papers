import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
Sparse tests with expansion modulo two.

Choose sixteen blocks independently in each row. If a set of s rows
has at most 9s distinct values, we can store 7s of its draws by giving
positions of equal draws instead of the values themselves. Counting
these encodings and taking the union over row sets leaves at least one
assignment for which all small sets have more than 9s distinct values.
-/

open Finset
open scoped Classical

namespace Sparse021

section Encoding
variable {P E : Type*} [DecidableEq P] [DecidableEq E]

/-- At each omitted position in K one of the recorded positions in D
carries the same value. -/
private def repeats (D K : Finset P) (x : P → E) : Prop :=
  ∀ p ∈ K, ∃ d ∈ D, d ∉ K ∧ x d = x p

private lemma omit_repeats (x : P → E) (D : Finset P) {r : ℕ}
    (h : (D.image x).card + r ≤ D.card) :
    ∃ K ∈ D.powersetCard r, repeats D K x := by
  have hw (a : ↥(D.image x)) : ∃ p ∈ D, x p = a.val :=
    mem_image.mp a.property
  choose f hf using hw
  let R := (D.image x).attach.image f
  have hR : R.card ≤ (D.image x).card := by
    exact card_image_le.trans card_attach.le
  have hcard : r ≤ (D \ R).card := by
    have := card_le_card_sdiff_add_card (s := D) (t := R)
    omega
  obtain ⟨K, hK, hr⟩ := exists_subset_card_eq hcard
  refine ⟨K, mem_powersetCard.mpr ⟨hK.trans sdiff_subset, hr⟩, ?_⟩
  intro p hp
  let a : ↥(D.image x) := ⟨x p, mem_image_of_mem x (mem_sdiff.mp (hK hp)).1⟩
  have hfR : f a ∈ R := mem_image_of_mem f (mem_attach _ _)
  exact ⟨f a, (hf a).1, fun hfk => (mem_sdiff.mp (hK hfk)).2 hfR, (hf a).2⟩

variable [Fintype P] [Fintype E]

omit [DecidableEq E] in
private lemma count_repeats (D K : Finset P) :
    (univ.filter fun x : P → E => repeats D K x).card ≤
      D.card ^ K.card * Fintype.card E ^ (Fintype.card P - K.card) := by
  let A := univ.filter fun x : P → E => repeats D K x
  have h (x : ↥A) (p : ↥K) :
      ∃ d : ↥D, d.val ∉ K ∧ x.val d.val = x.val p.val := by
    obtain ⟨d, hd, hn, he⟩ := (mem_filter.mp x.property).2 p.val p.property
    exact ⟨⟨d, hd⟩, hn, he⟩
  choose ref href using h
  let save : ↥A → (↥K → ↥D) × (↥(Kᶜ) → E) :=
    fun x => (ref x, fun p => x.val p.val)
  have hinj : Function.Injective save := by
    intro x y heq
    have hr : ref x = ref y := congrArg Prod.fst heq
    have hh : (fun p : ↥(Kᶜ) => x.val p.val) = (fun p => y.val p.val) :=
      congrArg Prod.snd heq
    have hold (p : P) (hp : p ∉ K) : x.val p = y.val p :=
      congrFun hh ⟨p, mem_compl.mpr hp⟩
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ K
    · let u : ↥K := ⟨p, hp⟩
      calc
        x.val p = x.val (ref x u).val := (href x u).2.symm
        _ = y.val (ref x u).val := hold _ (href x u).1
        _ = y.val (ref y u).val := by rw [hr]
        _ = y.val p := (href y u).2
    · exact hold p hp
  have hb := Fintype.card_le_of_injective save hinj
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, card_compl] using hb

private lemma count_compressed (D : Finset P) (r : ℕ) :
    (univ.filter fun x : P → E => (D.image x).card + r ≤ D.card).card ≤
      2 ^ D.card * (D.card ^ r * Fintype.card E ^ (Fintype.card P - r)) := by
  let family := fun K : Finset P => univ.filter fun x : P → E => repeats D K x
  have hsub : (univ.filter fun x : P → E => (D.image x).card + r ≤ D.card) ⊆
      (D.powersetCard r).biUnion family := by
    intro x hx
    obtain ⟨K, hK, hr⟩ := omit_repeats x D (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨K, hK, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  have hsize : (D.powersetCard r).card ≤ 2 ^ D.card := by
    rw [← card_powerset]
    exact card_le_card (fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1)
  apply (card_le_card hsub).trans
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_) (Nat.mul_le_mul_right _ hsize)
  intro K hK
  rw [← (mem_powersetCard.mp hK).2]
  exact count_repeats D K

end Encoding

/-- The factor h pays for the union over all positive sizes up to h. -/
private lemma arithmetic {m n h s : ℕ} (hm : h ≤ m)
    (hsmall : h * m * 2 ^ 16 * (16 * h) ^ 7 < n ^ 7)
    (hs : 0 < s) (hsh : s ≤ h) :
    h * (m ^ s * (2 ^ (16 * s) * ((16 * s) ^ (7 * s) * n ^ (16 * m - 7 * s)))) <
      n ^ (16 * m) := by
  have hn : 0 < n := by
    by_contra hn
    rw [show n = 0 by omega] at hsmall
    simp at hsmall
  have hpow : h ≤ h ^ s := by
    simpa only [pow_one] using Nat.pow_le_pow_right (hs.trans_le hsh) (show 1 ≤ s from hs)
  have hc : (16 * s) ^ (7 * s) ≤ (16 * h) ^ (7 * s) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 hsh) _
  calc
    _ ≤ h ^ s * (m ^ s * (2 ^ (16 * s) * ((16 * h) ^ (7 * s) * n ^ (16 * m - 7 * s)))) :=
      Nat.mul_le_mul hpow (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ hc)))
    _ = (h * m * 2 ^ 16 * (16 * h) ^ 7) ^ s * n ^ (16 * m - 7 * s) := by
      rw [pow_mul, pow_mul, mul_pow _ _ s, mul_pow (h * m) _ s, mul_pow h m s]
      simp only [Nat.mul_assoc]
    _ < (n ^ 7) ^ s * n ^ (16 * m - 7 * s) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hsmall hs.ne') (Nat.pow_pos hn)
    _ = n ^ (16 * m) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (show 7 * s ≤ 16 * m by omega)]

section Draws
variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

private def positions (T : Finset I) : Finset (I × Fin 16) := T ×ˢ univ

omit [Fintype I] [DecidableEq I] in
private lemma positions_card (T : Finset I) : (positions T).card = 16 * T.card := by
  simp [positions, card_product, mul_comm]

private def bad (T : Finset I) : Finset (I × Fin 16 → E) :=
  univ.filter fun x => ((positions T).image x).card + 7 * T.card ≤ (positions T).card

private def badSize (I E : Type*) [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (s : ℕ) : Finset (I × Fin 16 → E) :=
  (univ.powersetCard s).biUnion bad

private lemma badSize_bound {h s : ℕ} (hm : h ≤ Fintype.card I)
    (hsmall : h * Fintype.card I * 2 ^ 16 * (16 * h) ^ 7 < Fintype.card E ^ 7)
    (hs : 0 < s) (hsh : s ≤ h) :
    h * (badSize I E s).card < Fintype.card (I × Fin 16 → E) := by
  have hT : (univ.powersetCard s : Finset (Finset I)).card ≤ Fintype.card I ^ s := by
    rw [card_powersetCard, card_univ]
    exact Nat.choose_le_pow _ _
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card I) 16]
  apply lt_of_le_of_lt _ (arithmetic hm hsmall hs hsh)
  apply Nat.mul_le_mul_left
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_) (Nat.mul_le_mul_right _ hT)
  intro T hTs
  have heq : T.card = s := (mem_powersetCard.mp hTs).2
  have hc := count_compressed (E := E) (positions T) (7 * T.card)
  rw [positions_card, heq, Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card I) 16] at hc
  unfold bad
  rw [positions_card, heq]
  exact hc

private lemma exists_draws {h : ℕ} (hpos : 0 < h) (hm : h ≤ Fintype.card I)
    (hsmall : h * Fintype.card I * 2 ^ 16 * (16 * h) ^ 7 < Fintype.card E ^ 7) :
    ∃ x : I × Fin 16 → E, ∀ T : Finset I, 0 < T.card → T.card ≤ h →
      9 * T.card < ((positions T).image x).card := by
  let f := fun j => badSize I E (j+1)
  have hall : ((range h).biUnion f).card < (univ : Finset (I × Fin 16 → E)).card := by
    apply Nat.lt_of_mul_lt_mul_left (a := h)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left h card_biUnion_le)
    rw [mul_sum]
    calc
      _ < ∑ _j ∈ range h, Fintype.card (I × Fin 16 → E) := by
        apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hpos.ne')
        intro j hj
        exact badSize_bound hm hsmall (Nat.succ_pos j) (mem_range.mp hj)
      _ = _ := by simp
  obtain ⟨x, _, hx⟩ := exists_mem_not_mem_of_card_lt_card hall
  refine ⟨x, fun T hp hs => ?_⟩
  by_contra hbad
  apply hx
  refine mem_biUnion.mpr ⟨T.card - 1, mem_range.mpr (by omega), ?_⟩
  change x ∈ (univ.powersetCard (T.card - 1 + 1)).biUnion bad
  refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨subset_univ _, by omega⟩, ?_⟩
  exact mem_filter.mpr ⟨mem_univ _, by rw [positions_card]; omega⟩

/-- Multiplicity modulo two for the sixteen draws in row i. -/
private def incidence (x : I × Fin 16 → E) (i : I) (e : E) : ZMod 2 :=
  ∑ j, if x (i,j) = e then 1 else 0

omit [Fintype I] [DecidableEq I] in
private lemma incidence_sparse (x : I × Fin 16 → E) (i : I) :
    (univ.filter fun e => incidence x i e ≠ 0).card ≤ 16 := by
  let L := (univ : Finset (Fin 16)).image (fun j => x (i,j))
  have hs : (univ.filter fun e => incidence x i e ≠ 0) ⊆ L := by
    intro e he
    by_contra hn
    have hne (j : Fin 16) : x (i,j) ≠ e :=
      fun h => hn (mem_image.mpr ⟨j, mem_univ _, h⟩)
    exact (mem_filter.mp he).2 (by simp [incidence, hne])
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

omit [Fintype I] [DecidableEq I] [Fintype E] in
private lemma incidence_sum (x : I × Fin 16 → E) (T : Finset I) (e : E) :
    (∑ i ∈ T, incidence x i e) =
      (((positions T).filter fun p => x p = e).card : ZMod 2) := by
  rw [card_filter, Nat.cast_sum, positions, sum_product]
  simp [incidence, apply_ite]

omit [Fintype I] [DecidableEq I] in
private lemma odd_fibers (x : I × Fin 16 → E) (T : Finset I) :
    2 * ((positions T).image x).card ≤ (positions T).card +
      (univ.filter fun e => (∑ i ∈ T, incidence x i e) ≠ 0).card := by
  let D := positions T
  have hpt (e : E) :
      (if e ∈ D.image x then 2 else 0) ≤
        (D.filter fun p => x p = e).card +
          (if (∑ i ∈ T, incidence x i e) ≠ 0 then 1 else 0) := by
    split
    next he =>
      obtain ⟨p, hp, hx⟩ := mem_image.mp he
      have hpos : 0 < (D.filter fun p => x p = e).card :=
        card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hx⟩⟩
      by_cases h : (D.filter fun p => x p = e).card = 1
      · have ho : (∑ i ∈ T, incidence x i e) ≠ 0 := by
          rw [incidence_sum, h, Nat.cast_one]
          exact one_ne_zero
        rw [if_pos ho]
        omega
      · omega
    next => exact Nat.zero_le _
  have hsum : (∑ e, (D.filter fun p => x p = e).card) = D.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have h := sum_le_sum (s := univ) (fun e _ => hpt e)
  rw [← sum_filter, sum_const, smul_eq_mul, sum_add_distrib, hsum, ← card_filter] at h
  simp only [filter_mem_eq_inter, univ_inter, mul_comm _ 2] at h
  exact h

/-- Sufficient numerical conditions for the parity expansion of sparse rows.
The statement quantifies over every subset of at most t+1 rows. -/
theorem exists_sparse {t : ℕ} (hm : t + 1 ≤ Fintype.card I)
    (hsmall : (t + 1) * Fintype.card I * 2 ^ 16 * (16 * (t + 1)) ^ 7 < Fintype.card E ^ 7) :
    ∃ test : I → E → ZMod 2,
      (∀ i, (univ.filter fun e => test i e ≠ 0).card ≤ 16) ∧
      ∀ T : Finset I, T.card ≤ t + 1 →
        2 * T.card ≤ (univ.filter fun e => (∑ i ∈ T, test i e) ≠ 0).card := by
  obtain ⟨x, hx⟩ := exists_draws (Nat.succ_pos t) hm hsmall
  refine ⟨incidence x, incidence_sparse x, ?_⟩
  intro T hT
  by_cases hp : T.card = 0
  · rw [hp, mul_zero]
    exact Nat.zero_le _
  have hu := hx T (Nat.pos_of_ne_zero hp) hT
  have ho := odd_fibers x T
  rw [positions_card] at ho
  omega

end Draws

/-- The arithmetic condition follows from k ≥ 32 in the intended family. -/
private lemma large_parameters {k q : ℕ} (hk : 32 ≤ k) (hq : q = 2 ^ k) :
    2 * q ≤ 1024 * k * q ^ 3 ∧
    (2 * q) * (1024 * k * q ^ 3) * 2 ^ 16 * (16 * (2 * q)) ^ 7 < (q ^ 2) ^ 7 := by
  have hkq : k < q := by rw [hq]; exact Nat.lt_pow_self (by decide)
  have hp : 0 < q := by omega
  have h2 : 2 ^ 62 ≤ q ^ 2 := by
    rw [hq, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · have hq3 : q ≤ q ^ 3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hp (show 1 ≤ (3 : ℕ) by decide)
    exact Nat.mul_le_mul (by omega) hq3
  calc
    _ = 2 ^ 62 * k * q ^ 11 := by ring
    _ < 2 ^ 62 * q * q ^ 11 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hkq (Nat.pow_pos (by decide)))
        (Nat.pow_pos hp)
    _ ≤ q ^ 2 * q * q ^ 11 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    _ = (q ^ 2) ^ 7 := by ring

/-- Instantiation for q = 2^k, q² blocks and 1024 k q bits per block.
The rows are indexed by all individual bits. -/
theorem exists_sparse_double {E B : Type*} [Fintype E] [Fintype B]
    [DecidableEq E] [DecidableEq B] {k q : ℕ} (hk : 32 ≤ k) (hq : q = 2 ^ k)
    (hE : Fintype.card E = q ^ 2) (hB : Fintype.card B = 1024 * k * q) :
    ∃ test : E × B → E → ZMod 2,
      (∀ i, (univ.filter fun e => test i e ≠ 0).card ≤ 16) ∧
      ∀ T : Finset (E × B), T.card ≤ 2 * q →
        2 * T.card ≤ (univ.filter fun e => (∑ i ∈ T, test i e) ≠ 0).card := by
  have hI : Fintype.card (E × B) = 1024 * k * q ^ 3 := by
    rw [Fintype.card_prod, hE, hB]
    ring
  obtain ⟨hm, hn⟩ := large_parameters hk hq
  have hp : 0 < q := by rw [hq]; exact Nat.pow_pos (by decide)
  have heq : 2 * q - 1 + 1 = 2 * q := by omega
  have H := exists_sparse (I := E × B) (E := E) (t := 2 * q - 1)
  rw [heq] at H
  exact H (by rw [hI]; exact hm) (by rw [hI, hE]; exact hn)

/-- Instantiation for q = 2^k, q² blocks and 1024 k q bits per block.
The rows are indexed by all individual bits. -/
theorem exists_sparse_power {E B : Type*} [Fintype E] [Fintype B]
    [DecidableEq E] [DecidableEq B] {k q : ℕ} (hk : 32 ≤ k) (hq : q = 2 ^ k)
    (hE : Fintype.card E = q ^ 2) (hB : Fintype.card B = 1024 * k * q) :
    ∃ test : E × B → E → ZMod 2,
      (∀ i, (univ.filter fun e => test i e ≠ 0).card ≤ 16) ∧
      ∀ T : Finset (E × B), T.card ≤ q + 1 →
        2 * T.card ≤ (univ.filter fun e => (∑ i ∈ T, test i e) ≠ 0).card := by
  obtain ⟨test, hs, he⟩ := exists_sparse_double hk hq hE hB
  have hp : 0 < q := by rw [hq]; exact Nat.pow_pos (by decide)
  exact ⟨test, hs, fun T hT => he T (by omega)⟩

end Sparse021
