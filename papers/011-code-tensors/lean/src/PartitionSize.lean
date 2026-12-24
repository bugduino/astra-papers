import Codes
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R : Type} [DecidableEq R] {r t j : ℕ}

theorem partition_size (P : Finset (Finset R)) (h : j+t=r)
    (sz : ∑ S ∈ P, S.card = r+t) (M : Finset R) (hm : M ∈ P)
    (largest : ∀ S ∈ P, S.card ≤ M.card) :
    (∑ S ∈ P, (S.card-r)) = M.card-r ∧
    (∑ S ∈ P, min j (S.card-t)) ≤ j := by
  let D := P.erase M
  have E : M.card + ∑ S ∈ D, S.card = r+t := (add_sum_erase _ _ hm).trans sz
  have b (S) (hs : S ∈ D) : S.card ≤ ∑ T ∈ D, T.card :=
    single_le_sum (f := card) (fun _ _ => Nat.zero_le _) hs
  have d (S) (hs : S ∈ D) : S.card ≤ r := by
    have := b S hs
    have := largest S (mem_of_mem_erase hs)
    omega
  constructor
  · rw [← add_sum_erase _ _ hm,sum_eq_zero (s := D)
      (fun S hs => Nat.sub_eq_zero_of_le (d S hs)),add_zero]
  · rw [← add_sum_erase _ _ hm]
    by_cases H : ∃ S ∈ D, t ≤ S.card
    · obtain ⟨S,hs,hh⟩ := H
      have l := largest S (mem_of_mem_erase hs)
      have W : S.card + ∑ T ∈ D.erase S, T.card = ∑ T ∈ D, T.card := add_sum_erase _ _ hs
      have V : (∑ T ∈ D.erase S, min j (T.card-t)) ≤ ∑ T ∈ D.erase S, T.card :=
        sum_le_sum fun T _ => by omega
      change min j (M.card-t) + (∑ T ∈ D, min j (T.card-t)) ≤ j
      rw [← add_sum_erase _ _ hs]
      omega
    · have Z : ∑ S ∈ D, min j (S.card-t) = 0 := by
        apply sum_eq_zero
        intro S hs
        have := show ¬ t ≤ S.card from fun w => H ⟨_,hs,w⟩
        omega
      change min j (M.card-t) + (∑ T ∈ D, min j (T.card-t)) ≤ j
      rw [Z,add_zero]
      exact min_le_left _ _
end Candidate
