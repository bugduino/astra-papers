import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite product sampling and exact planting identities. -/
noncomputable section
namespace Frag
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p q : ℝ}

/-- The product law on subsets of a finite ground set. -/
def ber (p : ℝ) (s : Finset V) := p ^ s.card * (1 - p) ^ (Fintype.card V - s.card)

/-- The empty containment test bounds total mass by one. -/
structure Spread (R : ℝ) (μ : Finset V → ℝ) : Prop where
  nn : ∀ x, 0 ≤ μ x
  cap : ∀ T : Finset V, (∑ x, if T ⊆ x then μ x else 0) ≤ (R ^ T.card)⁻¹

theorem Spread.mass_le_one {R : ℝ} {μ : Finset V → ℝ} (h : Spread R μ) :
    ∑ x, μ x ≤ 1 := by simpa using h.cap ∅

omit [DecidableEq V] in
theorem ber_nn (hp : 0 ≤ p) (h1 : p ≤ 1) (s : Finset V) : 0 ≤ ber p s :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr h1) _)

omit [Fintype V] in
lemma binom (U : Finset V) (x y : ℝ) :
    (∑ T ∈ U.powerset, x ^ T.card * y ^ (U \ T).card) = (x+y)^U.card := by
  simpa only [prod_const] using (Finset.prod_add (fun _ => x) (fun _ => y) U).symm

theorem ber_sum (p : ℝ) (V : Type*) [Fintype V] [DecidableEq V] :
    (∑ s : Finset V, ber p s) = 1 := by
  have hh (T : Finset V) : (univ \ T).card = Fintype.card V - T.card := by
    rw [card_sdiff (subset_univ _), card_univ]
  simpa only [ber, powerset_univ, hh, show p + (1 - p) = 1 by ring, one_pow] using binom (univ : Finset V) p (1-p)

/-- Probability of the planted union, with its likelihood denominator cleared. -/
theorem plant_eq (p : ℝ) (x U : Finset V) :
    (∑ B : Finset V, if B ∪ x = U then ber p B else 0) * p ^ x.card =
      if x ⊆ U then ber p U else 0 := by
  by_cases hx : x ⊆ U
  · rw [if_pos hx, ← sum_filter, sum_mul]
    have h := binom x p (1-p)
    rw [show p + (1 - p) = 1 by ring, one_pow] at h
    conv_rhs => rw [← mul_one (ber p U), ← h, mul_sum]
    symm
    refine sum_bij' (fun T _ => (U \ x) ∪ T) (fun B _ => B ∩ x) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_powerset] at hT
      simp only [mem_filter, mem_univ, true_and, union_assoc, union_eq_right.mpr hT,
        sdiff_union_of_subset hx]
    · intro B _
      exact mem_powerset.mpr inter_subset_right
    · intro T hT
      rw [mem_powerset] at hT
      ext i
      simp only [mem_inter, mem_union, mem_sdiff]
      exact ⟨fun h => h.1.resolve_left (fun hn => hn.2 h.2), fun ht => ⟨Or.inr ht, hT ht⟩⟩
    · intro B hB
      change (U \ x) ∪ (B ∩ x) = B
      rw [← (mem_filter.mp hB).2]
      ext i
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    · intro T hT
      rw [mem_powerset] at hT
      have hd : Disjoint (U \ x) T :=
        disjoint_left.mpr fun _ hi ht => (mem_sdiff.mp hi).2 (hT ht)
      have hu := card_le_univ U
      have hxu := card_le_card hx
      have htx := card_le_card hT
      unfold ber
      rw [card_union_of_disjoint hd, card_sdiff hx, card_sdiff hT]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, mul_right_comm _ _ (p^x.card), ← pow_add]
      congr 2 <;> omega
  · have hn (B : Finset V) : B ∪ x ≠ U := fun h =>
      hx (h ▸ (subset_union_right : x ⊆ B ∪ x))
    simp [hn, hx]

def like (p : ℝ) (x U : Finset V) := if x ⊆ U then (p ^ x.card)⁻¹ else 0

omit [Fintype V] in
lemma like_nn (hp : 0 ≤ p) (x U : Finset V) : 0 ≤ like p x U := by
  unfold like
  split <;> positivity

theorem plant (hp : 0 < p) (x : Finset V) (f : Finset V → ℝ) :
    (∑ B, ber p B * f (B ∪ x)) = ∑ U, ber p U * (like p x U * f U) := by
  calc
    _ = ∑ B, ∑ U : Finset V, (if B ∪ x = U then ber p B else 0) * f U := by
      simp only [ite_mul, zero_mul, Fintype.sum_ite_eq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun U _ => ?_
      rw [← sum_mul, ← mul_assoc, (eq_div_iff (pow_ne_zero _ hp.ne')).mpr
          (plant_eq p x U)]
      simp [like, div_eq_mul_inv, mul_ite, ite_mul]

theorem like_sum (hp : 0 < p) (x : Finset V) :
    (∑ U, ber p U * like p x U) = 1 := by
  simpa only [mul_one, ber_sum] using (plant hp x (fun _ => 1)).symm

theorem contains (hp : 0 < p) (x : Finset V) :
    (∑ U, if x ⊆ U then ber p U else 0) = p ^ x.card := by
  have h := congrArg (· * p ^ x.card) (like_sum hp x)
  simp only [sum_mul, mul_assoc, like, ite_mul, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'),
    zero_mul, mul_ite, mul_one, mul_zero, one_mul] at h
  exact h

/-- A union of two independent product samples is product again. -/
theorem union (hp : 0 < p) (q : ℝ) (U : Finset V) :
    (∑ B : Finset V, ber p B * ∑ C : Finset V, if B ∪ C = U then ber q C else 0)
      = ber (p * (1-q) + q) U := by
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  calc
    _ = ∑ C ∈ U.powerset, q ^ C.card * (p * (1-q)) ^ (U \ C).card *
          ((1-p)*(1-q)) ^ (Fintype.card V - U.card) := by
      have hh : U.powerset = univ.filter (fun C => C ⊆ U) := by ext; simp
      rw [hh, sum_filter]
      refine sum_congr rfl fun C _ => ?_
      rw [← show (∑ B : Finset V, if B ∪ C = U then ber p B else 0) * ber q C =
          ∑ B, if B ∪ C = U then ber p B * ber q C else 0 by simp [sum_mul, ite_mul]]
      rw [(eq_div_iff (pow_ne_zero _ hp.ne')).mpr (plant_eq p C U)]
      split
      · rename_i h
        have h1 := card_le_card h
        have h2 := card_le_univ U
        unfold ber
        rw [card_sdiff h, mul_pow, mul_pow, mul_div_right_comm,
          show U.card = U.card - C.card + C.card by omega,
          Nat.sub_add_cancel h1, show Fintype.card V - C.card =
            U.card - C.card + (Fintype.card V - U.card) by omega, pow_add]
        field_simp
        rw [show p ^ U.card = p ^ (U.card - C.card) * p ^ C.card by rw [← pow_add, Nat.sub_add_cancel h1]]
        ring
      · simp
    _ = _ := by
      rw [← sum_mul, binom, ber, add_comm q, show (1-p)*(1-q) = 1-(p*(1-q)+q) by ring]

end Frag
