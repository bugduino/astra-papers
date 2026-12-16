import DeleteVertex
import Mathlib.Data.Nat.Factorial.Basic

/-! Any number of distinct isolated elements can be interleaved freely.
The factorial quotient is an exact integer. -/
namespace Study003.Orders.Delete
noncomputable section
open Classical Finset
variable {A : Type} [DecidableEq A] (R : A → A → Prop) {s t : Finset A}

theorem isolated_mul (sub : s ⊆ t)
    (iso : ∀ a ∈ t, a ∉ s → ∀ b ∈ t, ¬ R a b ∧ ¬ R b a) :
    count R t * s.card.factorial = count R s * t.card.factorial := by
  have H (w : Finset A) (hw : w ⊆ t) :
      count R (s ∪ w) * s.card.factorial = count R s * (s ∪ w).card.factorial := by
    induction w using Finset.induction_on with
    | empty => simp
    | @insert a w hn ih =>
      have ha := hw (mem_insert_self _ _)
      have h := fun b (hb : b ∈ w) => hw (mem_insert_of_mem hb)
      specialize ih h
      rw [union_insert]
      by_cases u : a ∈ s
      · rwa [insert_eq_of_mem (mem_union_left _ u)]
      have ne : a ∉ s ∪ w := by simp [u,hn]
      have ht : s ∪ w ⊆ t := union_subset sub h
      have ht' : insert a (s ∪ w) ⊆ t := insert_subset ha ht
      rw [free_count R ne (fun b hb => (iso _ ha u b (ht' hb)).1)
        (fun b hb => (iso _ ha u b (ht hb)).2),
        card_insert_of_not_mem ne,Nat.factorial_succ]
      rw [mul_right_comm,ih]
      ac_rfl
  simpa only [union_eq_right.mpr sub] using H t (Subset.refl _)

theorem isolated (sub : s ⊆ t)
    (iso : ∀ a ∈ t, a ∉ s → ∀ b ∈ t, ¬ R a b ∧ ¬ R b a) :
    count R t = count R s * (t.card.factorial / s.card.factorial) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos s.card)
  rw [isolated_mul R sub iso, mul_assoc,
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (card_le_card sub))]

end
end Study003.Orders.Delete
