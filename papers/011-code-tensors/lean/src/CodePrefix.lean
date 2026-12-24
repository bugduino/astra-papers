import RowFamily
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A]
  {S P : R → Type} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (P i)]
  (F : ∀ i, Scheme A (S i) (P i))

variable [Fintype A] [DecidableEq A] {r : ℕ} (C : HalfCode R A r)
omit [AddCommGroup A] in
theorem compatible (U : Finset R) (w : ↥C.words) :
    (∑ x : ↥C.words, if C.read U x = C.read U w then (1:ℕ) else 0) =
      Fintype.card A ^ (r-U.card) := by
  rcases le_total r U.card with h|h
  · simp [(C.determines h).eq_iff,Nat.sub_eq_zero_of_le h]
  obtain ⟨T,hd,ht⟩ := C.extra_exists U h
  let e := Equiv.ofBijective _ (C.two_blocks hd ht)
  let f (z : (U → A) × (T → A)) := if z.1 = C.read U w then (1:ℕ) else 0
  change (∑ x, f (e x)) = _
  rw [Equiv.sum_comp,Fintype.sum_prod_type_right]
  simp [f,Fintype.card_fun,show r-U.card=T.card by omega]

variable [∀ i, Fintype (S i)]
theorem prefix_count (c : ℝ) (w : ↥C.words) (s : ∀ i, S i) :
    (∑ x : ↥C.words, ∑ z : ∀ i, S i,
        if view F c (encode F (x.val,z)) = view F c (encode F (w.val,s))
        then (1:ℕ) else 0) =
    Fintype.card A ^ (r-(qualified F c).card) * ∏ i, (F i).kernelSize c := by
  simp_rw [count_matching]
  rw [← compatible C (qualified F c) w,sum_mul]
  apply sum_congr rfl
  intro x _
  unfold HalfCode.read
  split_ifs <;> simp_all
end Candidate.Row
