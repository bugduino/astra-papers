import ReadAll
import PartitionBudget
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {r : ℕ}
  (C : HalfCode R A r) {I S U V : Finset R}

variable [Nonempty A] {u : R → A → ℝ} {t : ℕ}

/-- The squared probability estimate in 537 (1). Disjointness among the
blocks themselves can be relaxed to a condition on their total size. -/
theorem marginal_product (p : probRow u I) (h : I.card+t=r)
    (P : Finset (Finset R)) (dis : ∀ S ∈ P, Disjoint S I)
    (size : ∑ S ∈ P, S.card = r+t)
    (M : Finset R) (hm : M ∈ P) (largest : ∀ S ∈ P, S.card ≤ M.card) :
    (Fintype.card A : ℝ)^(min t (r+t-M.card)) * (∏ S ∈ P, C.margSq u I S) ≤
      C.margSq u I Iᶜ := by
  let q : ℝ := Fintype.card A
  obtain ⟨eq,s⟩ := partition_size P h size M hm largest
  have E := partition_budget P I (fun S => min I.card (S.card-t))
    (fun S => q^S.card * C.margSq u I S) (fun S => q^(S.card-r))
    (fun i => q * rowSq u i) (fun _ hi => rowFloor p hi)
    (fun S _ => mul_nonneg (by unfold q; positivity) (C.marg_nn _ _ _))
    (fun _ _ => by unfold q; positivity)
    (fun S hs U hu hc => C.marg_scaled p h (dis S hs) hu hc) s
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,size,prod_pow_eq_pow_sum,eq,
    prod_mul_distrib,prod_const,← C.marg_all h u] at E
  let k := M.card-r+I.card+t
  have e : k + min t (r+t-M.card) = r+t := by
    have := single_le_sum (f := card) (fun _ _ => Nat.zero_le _) hm
    unfold k
    omega
  apply le_of_mul_le_mul_left _ (show 0 < q^k by unfold q; positivity)
  rw [← mul_assoc,← pow_add,e]
  apply E.trans
  change _ ≤ q^k * C.margSq u I Iᶜ
  unfold k
  rw [pow_add,pow_add]
  unfold q
  exact le_of_eq (by ring)
end Candidate.HalfCode
