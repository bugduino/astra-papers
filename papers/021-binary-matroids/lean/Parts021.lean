import Local021
import Average021
import Patterns021
noncomputable section
namespace StrictRank
open Finset Matrix Features021 Groups021
open scoped Classical Matrix
variable {E B I : Type} [Fintype E] [Fintype B] [Fintype I]
variable {d u H : ℕ} {p δ : ℝ}

omit [Fintype I] in
theorem bigPart (i : Cell E B u d H p δ)
    {A : Finset (Word E B)} (ha : ((points i).card : ℝ) ≤ δ * A.card)
    (hp : 0 < p) : (H:ℝ) ≤ 2*p^d*δ*A.card :=
  (cellGood i).2.2.1.trans (by
    rw [mul_assoc (2*p^d)]
    exact mul_le_mul_of_nonneg_left ha (by positivity))

theorem compatible (i j : Cell E B u d H p δ)
    (test : I → E → Bit) (tw : I → Word E B → Bit) (t : ℕ) (l : ℕ)
    (hl : 2 ≤ l) (card : 2^Fintype.card B = l^128)
    (hp : 0 < p) (hδ : 1 ≤ δ)
    (h : 4*((ball I t).card:ℝ)*δ*(l:ℝ)^64 ≤ p)
    (q : ℝ) (hq : 0 < q)
    (hq' : q * 2 * (2*p^d*δ)^2 ≤ (H:ℝ)^2) :
    Patterns021.Compatible test tw i j
      (localGroup (edge test) t (Patterns021.exposed (pins i) (pins j)))
      (pays (walsh E B) (trunc (walsh E B) (chars test tw) (ball I t)) q) := by
  intro A D _ _ hi hj ha hb ok
  let P := ball I t
  have P₀ : (∅ : Finset I) ∈ P := by simp [P]
  have hc : (1:ℝ) ≤ P.card := by
    exact_mod_cast (show 1 ≤ P.card from card_pos.mpr ⟨_,P₀⟩)
  have he (T : Finset I) (ht : T ∈ P) :
      -((A.card:ℝ) * D.card) ≤ 2 * P.card * ∑ x ∈ A, ∑ y ∈ D, chars test tw T x y := by
    by_cases sub : edge test T ⊆ (pins i).1.val ∪ (pins j).1.val
    · have hT : T ∈ localGroup (edge test) t ((pins i).1.val ∪ (pins j).1.val) :=
        mem_filter.mpr ⟨ht,sub⟩
      refine (neg_nonpos.mpr (by positivity)).trans (mul_nonneg (by positivity)
        (sum_nonneg fun x hx => sum_nonneg fun y hy => ?_))
      rw [ok x hx y hy T hT]
      exact zero_le_one
    · have est := oscillation i j test tw T hi hj ha hb l hl card _ hc hp hδ h sub
      rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * (P.card : ℝ)), ← abs_mul] at est
      exact (abs_le.mp est).1
  apply pays_ind _ _ _ _ _ hq.le
  have hsc := score_lower test tw P A D P₀ he
  have pd : 0 < δ := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < 2*(2*p^d*δ)^2 by positivity)
  calc
    _ = _ := (mul_assoc q 2 ((2*p^d*δ)^2)).symm
    _ ≤ _ := hq'
    _ ≤ (2*p^d*δ*A.card)*(2*p^d*δ*D.card) := by
      rw [sq]
      exact mul_le_mul (bigPart i ha hp) (bigPart j hb hp) (by positivity) (by positivity)
    _ = ((A.card:ℝ)*D.card) * (2*p^d*δ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsc (by positivity)
    _ = _ := by ring
end StrictRank
