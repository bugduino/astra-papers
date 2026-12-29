import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
open scoped symmDiff Classical

/-!
# Small boundary groups

The boundary map sends symmetric difference to symmetric difference. A window
condition controls the sets whose boundary is fully exposed and the two ends of
a toggle crossing the truncation radius. Keeping the exposure budget separate
from the toggle size also covers the weaker edge expansion of a cube.
-/
namespace Groups021
noncomputable section

def ball (I : Type) [Fintype I] (t : ℕ) :=
  univ.filter fun T : Finset I => T.card ≤ t

variable {I E : Type} {t d K h₀ : ℕ}

@[simp] theorem mem_ball [Fintype I] (T : Finset I) : T ∈ ball I t ↔ T.card ≤ t := by
  simp [ball]

/-- Every subset of size at most t can be listed with t slots and a blank symbol. -/
theorem ball_card (I : Type) [Fintype I] (t : ℕ) :
    (ball I t).card ≤ (1 + Fintype.card I)^t := by
  let decode (w : Fin t → Option I) := univ.filter fun i => ∃ j, w j = some i
  have sub : ball I t ⊆ univ.image decode := by
    intro T ht
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥T ≤ Fintype.card (Fin t) by
        simpa only [Fintype.card_coe, Fintype.card_fin] using (mem_ball T).mp ht)
    let w : Fin t → Option I := Function.extend f (fun a => some a.val) (fun _ => none)
    have on (a : ↥T) : w (f a) = some a.val :=
      f.injective.extend_apply (fun a => some a.val) (fun _ => none) a
    refine mem_image.mpr ⟨w, mem_univ _, ?_⟩
    ext i
    constructor
    · intro hi
      obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
      by_cases cover : ∃ a : ↥T, f a = j
      · obtain ⟨a, rfl⟩ := cover
        rw [on] at hj
        exact (Option.some.inj hj) ▸ a.property
      · have off : w j = none :=
          Function.extend_apply' (fun a : ↥T => some a.val) (fun _ => none) j cover
        rw [off] at hj
        contradiction
    · intro hi
      exact mem_filter.mpr ⟨mem_univ _, f ⟨i, hi⟩, on ⟨i, hi⟩⟩
  have bound := (card_le_card sub).trans card_image_le
  simpa only [card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    Nat.add_comm _ 1] using bound

theorem delta_card [DecidableEq I] (T W : Finset I) :
    (T ∆ W).card ≤ T.card + W.card := by
  apply le_trans _ (card_union_le T W)
  apply card_le_card
  intro i hi
  exact mem_union.mpr ((mem_symmDiff.mp hi).imp And.left And.left)

/-- A family containing a set that uses position i has exactly half of its
members containing i, provided the family is closed under translation. -/
theorem twice_occurrences [DecidableEq I] (G : Finset (Finset I))
    (closed : ∀ S ∈ G, ∀ T ∈ G, S ∆ T ∈ G) (i : I) (hi : i ∈ G.biUnion id) :
    2 * (∑ T ∈ G, if i ∈ T then 1 else 0 : ℕ) = G.card := by
  obtain ⟨W, hw, iw⟩ := mem_biUnion.mp hi
  change i ∈ W at iw
  let f (T : Finset I) : ℕ := if i ∈ T then 1 else 0
  have eq : ∑ T ∈ G, f T = ∑ T ∈ G, f (T ∆ W) := by
    exact sum_bij' (fun T _ => T ∆ W) (fun T _ => T ∆ W)
      (fun T ht => closed T ht W hw) (fun T ht => closed T ht W hw)
      (fun _ _ => symmDiff_symmDiff_cancel_right _ _)
      (fun _ _ => symmDiff_symmDiff_cancel_right _ _)
      (fun T _ => by rw [symmDiff_symmDiff_cancel_right])
  change 2 * (∑ T ∈ G, f T) = _
  rw [two_mul, show (∑ T ∈ G, f T) + ∑ T ∈ G, f T =
      (∑ T ∈ G, f T) + ∑ T ∈ G, f (T ∆ W) from congrArg ((∑ T ∈ G, f T) + ·) eq, ← sum_add_distrib]
  calc
    _ = ∑ _T ∈ G, (1 : ℕ) := by
      apply sum_congr rfl
      intro T _
      by_cases h : i ∈ T <;> simp [f, mem_symmDiff, iw, h]
    _ = _ := by simp

/-- Count incidences first by member, then by position. -/
theorem union_card [DecidableEq I] (G : Finset (Finset I)) (ne : G.Nonempty)
    (closed : ∀ S ∈ G, ∀ T ∈ G, S ∆ T ∈ G)
    (small : ∀ T ∈ G, T.card ≤ d) :
    (G.biUnion id).card ≤ 2*d := by
  let U := G.biUnion id
  have count (T : Finset I) (ht : T ∈ G) :
      (∑ i ∈ U, if i ∈ T then 1 else 0 : ℕ) = T.card := by
    have e : U.filter (fun i => i ∈ T) = T := by
      ext i
      exact mem_filter.trans ⟨And.right, fun hi => ⟨mem_biUnion.mpr ⟨T, ht, hi⟩, hi⟩⟩
    rw [← card_filter, e]
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  calc
    _ = ∑ _i ∈ U, G.card := by simp [U]
    _ = ∑ i ∈ U, 2 * (∑ T ∈ G, if i ∈ T then 1 else 0 : ℕ) :=
      sum_congr rfl fun i hi => (twice_occurrences G closed i hi).symm
    _ = 2 * ∑ T ∈ G, T.card := by
      rw [← mul_sum, sum_comm]
      exact congrArg (2 * ·) (sum_congr rfl count)
    _ ≤ 2 * ∑ _T ∈ G, d := Nat.mul_le_mul_left 2 (sum_le_sum small)
    _ = 2 * d * G.card := by simp [Nat.mul_comm G.card, Nat.mul_assoc]

/-- K bounds the number of exposed positions. The local toggles have size at
most d, and h₀ is a lower bound on both boundaries of a crossing. -/
def Window (edge : Finset I → Finset E) (t d K h₀ : ℕ) : Prop :=
  ∀ T : Finset I, T.card ≤ t+d →
    (K < (edge T).card ∨ T.card ≤ d) ∧ (t < T.card + d → h₀ ≤ (edge T).card)

/-- The case used for the sparse family, with K = 2d. -/
abbrev Expansion (edge : Finset I → Finset E) (t d h₀ : ℕ) := Window edge t d (2*d) h₀

section Local
variable [Fintype I] [DecidableEq E] {edge : Finset I → Finset E} {F : Finset E}

def localGroup (edge : Finset I → Finset E) (t : ℕ) (F : Finset E) :=
  (ball I t).filter fun T => edge T ⊆ F

@[simp] theorem mem_local (T : Finset I) :
    T ∈ localGroup edge t F ↔ T.card ≤ t ∧ edge T ⊆ F := by
  simp [localGroup]

theorem local_nonempty (hzero : edge ∅ = ∅) :
    (localGroup edge t F).Nonempty :=
  ⟨∅, (mem_local _).mpr ⟨by simp, by rw [hzero]; exact empty_subset _⟩⟩

theorem local_small (h : Window edge t d K h₀) (hF : F.card ≤ K) :
    ∀ T ∈ localGroup edge t F, T.card ≤ d := by
  intro T ht
  obtain ⟨sz, inside⟩ := (mem_local T).mp ht
  exact (h T (sz.trans (Nat.le_add_right _ _))).1.resolve_left
    (not_lt.mpr ((card_le_card inside).trans hF))

variable [DecidableEq I]

theorem local_closed (add : ∀ S T, edge (S ∆ T) = edge S ∆ edge T)
    (h : Window edge t d K h₀) (ht : 2*d ≤ t) (hF : F.card ≤ K) :
    ∀ S ∈ localGroup edge t F, ∀ T ∈ localGroup edge t F, S ∆ T ∈ localGroup edge t F := by
  intro S hs T hT
  refine (mem_local _).mpr ⟨?_, ?_⟩
  · have a := local_small h hF S hs
    have b := local_small h hF T hT
    exact (delta_card S T).trans (by omega)
  · rw [add]
    intro e he
    rcases mem_symmDiff.mp he with es|et
    · exact ((mem_local _).mp hs).2 es.1
    · exact ((mem_local _).mp hT).2 et.1

theorem local_union (zero : edge ∅ = ∅) (add : ∀ S T, edge (S ∆ T) = edge S ∆ edge T)
    (h : Window edge t d K h₀) (ht : 2*d ≤ t) (hF : F.card ≤ K) :
    ((localGroup edge t F).biUnion id).card ≤ 2*d :=
  union_card _ (local_nonempty zero) (local_closed add h ht hF) (local_small h hF)

omit [DecidableEq E] in
/-- If a small toggle exits the ball, both endpoints lie in the expansion window. -/
theorem crossing (h : Window edge t d K h₀) {W : Finset I} (hw : W.card ≤ d) :
    ∀ T ∈ ball I t, T ∆ W ∉ ball I t →
      h₀ ≤ (edge T).card ∧ h₀ ≤ (edge (T ∆ W)).card := by
  intro T ht ho
  have a := (mem_ball T).mp ht
  have b := lt_of_not_ge (mt (mem_ball _).mpr ho)
  have c := delta_card T W
  exact ⟨(h T (by omega)).2 (by omega), (h (T ∆ W) (by omega)).2 (by omega)⟩

theorem local_crossing (h : Window edge t d K h₀) (hF : F.card ≤ K) :
    ∀ W ∈ localGroup edge t F, ∀ T ∈ ball I t, T ∆ W ∉ ball I t →
      h₀ ≤ (edge T).card ∧ h₀ ≤ (edge (T ∆ W)).card :=
  fun W hw => crossing h (local_small h hF W hw)

omit [DecidableEq E] in
theorem singleton_crossing (h : Window edge t d K h₀) (hd : 1 ≤ d) (i : I) :
    ∀ T ∈ ball I t, T ∆ {i} ∉ ball I t →
      h₀ ≤ (edge T).card ∧ h₀ ≤ (edge (T ∆ {i})).card :=
  crossing h (by simpa only [card_singleton] using hd)
end Local

section ExpansionSources
variable {edge : Finset I → Finset E}

/-- Doubling through 2t suffices. -/
theorem expansion_twice (ht : 2*d ≤ t)
    (bound : ∀ T : Finset I, 1 ≤ T.card → T.card ≤ 2*t → 2*T.card ≤ (edge T).card) :
    Expansion edge t d t := by
  intro T hs
  have large : 2*T.card ≤ (edge T).card := by
    by_cases ne : 1 ≤ T.card
    · exact bound T ne (by omega)
    · omega
  omega

/-- Linear expansion through 2t handles a cube by allowing d exposed
positions and d tests in a toggle, at the lower threshold t/2. -/
theorem window_linear (ht : 2*d ≤ t)
    (bound : ∀ T : Finset I, T.card ≤ 2*t → T.card ≤ (edge T).card) :
    Window edge t d d (t/2) := by
  intro T hs
  have large := bound T (by omega)
  omega

/-- The expected symmetric-difference inequality for a cube with 4t vertices
implies the linear expansion used above. -/
theorem window_cube (ht : 2*d ≤ t) (pos : 0 < t)
    (bound : ∀ T : Finset I, T.card ≤ 2*t →
      2 * T.card * (4*t - T.card) ≤ 4*t * (edge T).card) :
    Window edge t d d (t/2) := by
  apply window_linear ht
  intro T hs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*t by omega)
  calc
    4*t*T.card = 2*T.card*(2*t) := by
      rw [show 4*t = 2*(2*t) by omega, Nat.mul_assoc, Nat.mul_comm (2*t), Nat.mul_assoc]
    _ ≤ 2*T.card*(4*t - T.card) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := bound T hs

variable [DecidableEq I] [DecidableEq E]

/-- At most sixteen boundary positions per singleton give a linear bound for
every set, since any symmetric difference is contained in the union. -/
theorem edge_upper (zero : edge ∅ = ∅) (add : ∀ S T, edge (S ∆ T) = edge S ∆ edge T)
    (single : ∀ i, (edge {i}).card ≤ 16) (S : Finset I) :
    (edge S).card ≤ 16 * S.card := by
  induction S using Finset.induction_on with
  | empty => simp [zero]
  | @insert i S hi ih =>
    have eq : insert i S = {i} ∆ S := by
      ext j
      by_cases ji : j = i
      · subst j
        simp [mem_symmDiff, hi]
      · simp [mem_symmDiff, ji]
    rw [card_insert_of_not_mem hi, eq, add]
    exact (delta_card _ _).trans (by have := single i; omega)

/-- The original doubling hypothesis through t+1 also suffices with singleton
cost at most 16. For a larger set, compare it to a subset of size t+1. -/
theorem expansion_short (zero : edge ∅ = ∅) (add : ∀ S T, edge (S ∆ T) = edge S ∆ edge T)
    (single : ∀ i, (edge {i}).card ≤ 16) (ht : 16*d ≤ t)
    (bound : ∀ T : Finset I, 1 ≤ T.card → T.card ≤ t+1 → 2*T.card ≤ (edge T).card) :
    Expansion edge t d t := by
  intro T hs
  by_cases sm : T.card ≤ t+1
  · have large : 2*T.card ≤ (edge T).card := by
      by_cases ne : 1 ≤ T.card
      · exact bound T ne sm
      · omega
    omega
  obtain ⟨S, sub, sz⟩ := Finset.exists_subset_card_eq
    (show t+1 ≤ T.card by omega)
  have diff : (S ∆ T).card ≤ d := by
    have incl : S ∆ T ⊆ T \ S := by
      intro i hi
      rcases mem_symmDiff.mp hi with a|b
      · exact (a.2 (sub a.1)).elim
      · exact mem_sdiff.mpr b
    have c := card_sdiff_add_card_eq_card sub
    exact (card_le_card incl).trans (by omega)
  have lower := bound S (by omega) sz.le
  have upper := edge_upper zero add single (S ∆ T)
  have triangle : (edge S).card ≤ (edge (S ∆ T)).card + (edge T).card := by
    have i := delta_card (edge (S ∆ T)) (edge T)
    rw [← add, symmDiff_symmDiff_cancel_right] at i
    exact i
  omega

end ExpansionSources
end
end Groups021
