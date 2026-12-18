import Counting
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

namespace Astra
noncomputable section
open Classical Finset Module MvPolynomial
variable {σ α β : Type} [Fintype σ] [Fintype α] [Fintype β]
abbrev Poly (σ : Type) := MvPolynomial σ ℝ

/-- Count a triangular system of evaluations by the coefficient box.
Bounding individual degrees instead of the binomial coefficient suffices. -/
theorem triangular (P : α → Poly σ) (x : α → σ → ℝ) (r : α → ℕ) (D : ℕ)
    (degree : ∀ i, (P i).totalDegree ≤ D)
    (diag : ∀ i, eval (x i) (P i) ≠ 0)
    (tri : ∀ i j, i ≠ j → r i ≤ r j → eval (x i) (P j) = 0) :
    Fintype.card α ≤ (D+1)^Fintype.card σ := by
  let e (v : σ → Fin (D+1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  let A (i : α) (v : σ → Fin (D+1)) := coeff (e v) (P i)
  have lin : LinearIndependent ℝ A := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let Q := ∑ i, c i • P i
    have hdeg : Q.totalDegree ≤ D :=
      totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (degree i)
    have hzero : Q = 0 := by
      apply MvPolynomial.ext
      intro m
      by_cases hm : m ∈ Q.support
      · have hb : ∀ i, m i ≤ D := fun i =>
          (degreeOf_le_iff.mp ((degreeOf_le_totalDegree Q i).trans hdeg)) _ hm
        let v : σ → Fin (D+1) := fun i => ⟨m i,Nat.lt_succ_of_le (hb i)⟩
        have hmv : e v = m := by ext; simp [e,v]
        have hv := congrFun hc v
        simp only [sum_apply,Pi.smul_apply,A,hmv,Pi.zero_apply] at hv
        simpa only [Q,coeff_sum,coeff_smul,coeff_zero] using hv
      · rw [coeff_zero]
        exact not_not.mp (fun h => hm (mem_support_iff.mpr h))
    intro i
    by_contra hi
    have hs : (univ.filter fun j => c j ≠ 0).Nonempty :=
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨a,ha,hr⟩ := exists_min_image _ r hs
    have ev := congrArg (eval (x a)) hzero
    simp only [Q,map_sum,smul_eq_C_mul,map_mul,eval_C,map_zero] at ev
    rw [sum_eq_single a] at ev
    · exact (mul_ne_zero (mem_filter.mp ha).2 (diag a)) ev
    · intro b _ hba
      by_cases hz : c b = 0
      · rw [hz,zero_mul]
      · rw [tri a b (Ne.symm hba) (hr b (mem_filter.mpr ⟨mem_univ _,hz⟩)),mul_zero]
    · simp
  simpa [finrank_pi,Fintype.card_fun] using lin.fintype_card_le_finrank

lemma prod_degree {ι : Type} (s : Finset ι) (P : ι → Poly σ) {D : ℕ}
    (h : ∀ i ∈ s, (P i).totalDegree ≤ D) :
    (∏ i ∈ s, P i).totalDegree ≤ s.card * D := by
  refine (totalDegree_finset_prod _ _).trans ?_
  simpa using sum_le_card_nsmul _ _ _ h

/-- Different nonzero patterns yield a triangular evaluation system. -/
theorem zero_patterns (P : β → Poly σ) (x : α → σ → ℝ) (S : α → Finset β)
    (hinj : Function.Injective S)
    (hS : ∀ i b, b ∈ S i ↔ eval (x i) (P b) ≠ 0)
    {D : ℕ} (hD : ∀ b, (P b).totalDegree ≤ D) :
    Fintype.card α ≤ (Fintype.card β * D + 1)^Fintype.card σ := by
  apply triangular (fun i => ∏ b ∈ S i, P b) x (fun i => (S i).card)
  · intro i
    exact (prod_degree _ _ (D:=D) (fun b _ => hD b)).trans
      (Nat.mul_le_mul_right _ (card_le_univ _))
  · intro i
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun b hb => (hS i b).mp hb
  · intro i j hne hle
    have hn : ¬ S j ⊆ S i := fun hs =>
      hne (hinj (eq_of_subset_of_card_le hs hle).symm)
    obtain ⟨b,hb,hb'⟩ := not_subset.mp hn
    rw [map_prod]
    exact prod_eq_zero hb (not_not.mp (fun h => hb' ((hS i b).mpr h)))

/-- The numerators and denominator may use arbitrary real coefficients.
Only the attained outputs are discretized. The parameter points x i
may be selected independently for every attained output. -/
theorem grid_bound {D : ℕ} (P : β → Poly σ) (Q : Poly σ)
    (grid : Finset ℝ) (y : α → β → ℝ) (x : α → σ → ℝ)
    (hinj : Function.Injective y) (hy : ∀ i b, y i b ∈ grid)
    (hq : ∀ i, eval (x i) Q ≠ 0)
    (he : ∀ i b, eval (x i) (P b) = y i b * eval (x i) Q)
    (hd : ∀ b, (P b).totalDegree ≤ D) (hdq : Q.totalDegree ≤ D) :
    Fintype.card α ≤ (Fintype.card β * ((grid.card - 1)*D) + 1)^Fintype.card σ := by
  let L (b : β) (z : ℝ) := P b + (-z) • Q
  have hL (i b z) : eval (x i) (L b z) = (y i b - z) * eval (x i) Q := by
    simp only [L,smul_eq_C_mul,map_add,map_mul,eval_C,he]
    ring
  let A (i : α) (b : β) := ∏ z ∈ grid.erase (y i b), L b z
  apply triangular (fun i => ∏ b, A i b) x (fun _ => 0)
  · intro i
    rw [← card_univ]
    apply prod_degree
    intro b _
    unfold A
    rw [← card_erase_of_mem (hy i b)]
    apply prod_degree
    intro z _
    exact (totalDegree_add _ _).trans
      (max_le (hd b) ((totalDegree_smul_le _ _).trans hdq))
  · intro i
    simp only [A,map_prod,hL]
    apply prod_ne_zero_iff.mpr
    intro b _
    exact prod_ne_zero_iff.mpr fun z hz =>
      mul_ne_zero (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hz).1)) (hq i)
  · intro i j hn _
    have hex : ∃ b, y i b ≠ y j b := by
      by_contra! hz
      exact hn (hinj (funext hz))
    obtain ⟨b,hb⟩ := hex
    simp only [A,map_prod,hL]
    apply prod_eq_zero (mem_univ b)
    exact prod_eq_zero (mem_erase.mpr ⟨hb,hy i b⟩) (by simp)

#print axioms grid_bound
#print axioms zero_patterns
end
end Astra
