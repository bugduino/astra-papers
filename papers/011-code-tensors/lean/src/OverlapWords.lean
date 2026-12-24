import LayoutCost
import Equivalence
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  {I : Finset R} {n r t : ℕ}

namespace HalfCode
variable (M : HalfCode R A r)
def spread (u : I → A → ℂ) (i : R) : A → ℂ := if h : i ∈ I then u ⟨i,h⟩ else 0

omit [Fintype R] [Fintype A] [DecidableEq A] in
theorem spread_block (u : I → A → ℂ) (w : R → A) :
    block (spread u) I w = ‖pure u (readRows I w)‖ := by
  rw [block,← prod_coe_sort,pure,norm_prod]
  apply prod_congr rfl
  intro i _
  simp [spread,i.property,readRows]

theorem overlap_words (F : Layout I n r) (u : I → A → ℂ) (x : ArrayOn ↥Iᶜ A) :
    overlap (M.contract I (pure u)) x ≤
    ∑ i : ↥M.words, block (spread u) I i.val * ‖F.splitArray x (M.read F.L i,i.val ∘ F.J)‖ := by
  unfold overlap contract
  have E := sum_le_sum (s := (univ : Finset (↥Iᶜ → A))) (fun a _ =>
    mul_le_mul_of_nonneg_right
      (norm_sum_le univ (fun i : ↥M.words =>
        if M.read Iᶜ i = a then pure u (M.read I i) else 0)) (norm_nonneg (x a)))
  apply E.trans
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single_of_mem (M.read Iᶜ i) (mem_univ _)]
  · rw [if_pos rfl,spread_block,HalfCode.read,HalfCode.read,HalfCode.read,F.split_read]
  · intro j _ hj
    rw [if_neg (Ne.symm hj),norm_zero,zero_mul]

end HalfCode
end Candidate
