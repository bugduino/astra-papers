import Patterns021
import Scales021
noncomputable section
namespace StrictRank
open Finset Matrix Features021 Groups021 Patterns021 Scales021
open scoped Classical symmDiff Matrix

variable {E B I : Type} [Fintype E] [Fintype B] [Fintype I] [DecidableEq E] [DecidableEq I]
  {t d l : ℕ}

theorem crossingRank (test : I → E → Bit) (tw : I → Word E B → Bit)
    (bits : 2^Fintype.card B = l^128) (W : Finset I)
    (large : ∀ T ∈ ball I t, T ∆ W ∉ ball I t →
      128*d ≤ (edge test T).card ∧ 128*d ≤ (edge test (T ∆ W)).card) :
    Boundary (walsh E B) (chars test tw) (ball I t) (cost (Fintype.card E) d l) W := by
  have hh (T : Finset I) (ht : 128*d ≤ (edge test T).card) :
      (mask (walsh E B) (chars test tw T)).rank ≤ cost (Fintype.card E) d l := by
    refine (block_rank test tw T).trans ?_
    unfold cost
    rw [pow_mul,← bits]
    exact Nat.pow_le_pow_right (by positivity) (Nat.sub_le_sub_left ht _)
  intro T ht hn
  exact ⟨hh T (large T ht hn).1,hh (T ∆ W) (large T ht hn).2⟩

theorem badRank (test : I → E → Bit) (tw : I → Word E B → Bit)
    (bits : 2^Fintype.card B = l^128)
    (exp : Expansion (edge test) t d (128*d)) (a b : Pin E B d) :
    let c := (ball I t).card
    let B₀ := cost (Fintype.card E) d l
    (mask (trunc (walsh E B) (chars test tw) (ball I t)) (bad test tw t a b)).rank ≤
      c * (c * (B₀+B₀)) := by
  intro c B₀
  unfold bad
  refine (discardRank _ _ (chars_mul test tw) _ _ B₀ (fun W hw =>
    crossingRank test tw bits W (local_crossing exp (exposed_card a b) W hw))).trans ?_
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

theorem tableRank (test : I → E → Bit) (tw : I → Word E B → Bit)
    (bits : 2^Fintype.card B = l^128)
    (exp : Expansion (edge test) t d (128*d)) (hd : 1 ≤ d) :
    let c := (ball I t).card
    let B₀ := cost (Fintype.card E) d l
    (mask (trunc (walsh E B) (chars test tw) (ball I t)) (violations (chars test tw) univ)).rank ≤
      Fintype.card I * (c * (B₀+B₀)) := by
  intro c B₀
  rw [← card_univ]
  exact violationsRank _ _ (chars_mul test tw) _ _ B₀ fun i _ =>
    crossingRank test tw bits _ (singleton_crossing exp hd i)
end StrictRank
