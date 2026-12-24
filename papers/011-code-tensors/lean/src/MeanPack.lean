import GreedyMass
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {V H : Type} [Fintype V] [DecidableEq V] [Fintype H] [Nonempty H]

/-- Every vertex has bounded mean degree. A single graph and a single
independent set suffice for arbitrary nonnegative vertex weights. -/
theorem mean_pack (e : H → V → V → Prop) (hs : ∀ h i j, e h i j → e h j i)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (K : ℕ)
    (avg : ∀ i, ∑ h, (neighbours (e h) i).card ≤ Fintype.card H * K) :
    ∃ h : H, ∃ U : Finset V, (∀ i ∈ U, ∀ j ∈ U, e h i j → i=j) ∧
      ∑ i, w i ≤ (2 * ((2:ℝ)*K + 2)) * ∑ i ∈ U, w i := by
  let f (h : H) (i : V) := w i * (neighbours (e h) i).card
  let c (h : H) := ∑ i, f h i
  have E : ∑ h, c h ≤ (Fintype.card H : ℝ) * ((∑ i, w i) * K) := by
    unfold c
    rw [sum_comm,sum_mul,mul_sum]
    apply sum_le_sum
    intro i _
    simp only [f,← mul_sum]
    rw [mul_left_comm (Fintype.card H : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast avg i) (hw _)
  obtain ⟨h,_,lo⟩ := exists_min_image univ c univ_nonempty
  have lc : c h ≤ (∑ i, w i) * K := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card H by positivity)
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    exact (sum_le_sum lo).trans E
  let S := univ.filter (fun i => (neighbours (e h) i).card ≤ 2*K+1)
  have cut : (2*(K:ℝ)+2) * ∑ i ∈ Sᶜ, w i ≤ c h := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := f h) (subset_univ Sᶜ)
      (fun i _ _ => mul_nonneg (hw _) (Nat.cast_nonneg _)))
    apply sum_le_sum
    intro i hi
    have H' : 2*K+2 ≤ (neighbours (e h) i).card :=
      Nat.lt_of_not_ge (fun a => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _,a⟩))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast H') (hw _)
  obtain ⟨U,_,ok,B⟩ := weighted_greedy (e h) (hs h) w hw (2*K+1) S
    (fun _ hi => (mem_filter.mp hi).2)
  refine ⟨h,U,ok,?_⟩
  have L := cut.trans lc
  rw [← sum_add_sum_compl S] at L ⊢
  have mm : ∑ i ∈ Sᶜ, w i ≤ ∑ i ∈ S, w i := by
    by_contra! hgt
    have h0 := sum_nonneg (s := S) (fun i _ => hw i)
    nlinarith [mul_le_mul_of_nonneg_left hgt.le (Nat.cast_nonneg (α := ℝ) K)]
  push_cast at B
  linarith

end Candidate
