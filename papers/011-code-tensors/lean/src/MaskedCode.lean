import MaskedBound
import ProductBound
import Stage538
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {I L : Finset R}
  {n r t : ℕ} {J : Fin n ↪ R}

namespace HalfCode
variable (M : HalfCode R A r)
omit [Fintype A] [DecidableEq A] in
theorem output_unique (s : Remaining I L J r) (hi : I.card ≤ r) (x y : ↥M.words)
    (hx : M.read L x = M.read L y) (hy : x.val ∘ J = y.val ∘ J) : x=y := by
  let f := Function.Embedding.subtype (· ∈ L)
  let U := (univ.map f ∪ univ.map J) ∪ (∅ : Finset R)
  have hc : r ≤ U.card := by
    have H := s.positions univ univ ∅ (empty_subset _)
    rw [card_univ,card_univ,Fintype.card_fin,Fintype.card_coe,card_empty] at H
    change r ≤ ((univ.map f ∪ univ.map J) ∪ (∅ : Finset R)).card
    rw [H]
    have := s.size; omega
  apply M.determines hc
  funext i
  change x.val i.val = y.val i.val
  have E := i.property
  simp only [U,union_empty,mem_union] at E
  rcases E with h|h
  · obtain ⟨k,_,e⟩ := mem_map.mp h
    rw [← e]
    exact congrFun hx k
  · obtain ⟨k,_,e⟩ := mem_map.mp h
    rw [← e]
    exact congrFun hy k

omit [DecidableEq R] in
theorem target_whole (z : ↥M.words → ℂ) (p : Law) (J : Fin n ↪ R) (L : Finset R) :
    branch p (plain p) (M.target (Equiv.refl (↥L → A)) z J) =
      whole p (M.read L) (fun i : ↥M.words => i.val ∘ J) z := by
  funext u
  rw [branch,consume_formula,whole]
  simp only [target,mul_sum,Equiv.refl_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (i.val ∘ J) (mem_univ _)]
  · by_cases h : M.read L i = u.2
    · simp [h,kernel,plain]
    · simp [h,Ne.symm h]
  · intro j _ hj; simp [Ne.symm hj]
end HalfCode
end Candidate
