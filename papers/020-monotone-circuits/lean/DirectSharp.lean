import DirectBound
import DirectProfile

/-! The improved fixed-color estimate immediately following Proposition 2.1. -/
namespace Comparison.Direct
open Finset
noncomputable section

variable {V : Type} [DecidableEq V] {D c k s : ℕ} (C : Circuit (V × V) s)

/-- Charge each large union its exact sampling probability. -/
theorem weighted_cost (hD : 0 < D) (hc : 2 ≤ c) (p : ℝ)
    (hp : 0 ≤ p) (hsmall : p * D ≤ 1) :
    (∑ A ∈ forbidden C hD c, p ^ A.card) ≤
      (s : ℝ) * (5 ^ c * (p * D) ^ (c+1)) := by
  let F := fun i : Fin s => sets C hD c (C.left i) ×ˢ sets C hD c (C.right i)
  let f : (Σ _ : Fin s, Finset V × Finset V) → Finset V := fun x => x.2.1 ∪ x.2.2
  let w := fun A : Finset V => if c < A.card then p ^ A.card else 0
  have hw (A) : 0 ≤ w A := by unfold w; split <;> positivity
  have hsub : forbidden C hD c ⊆ (univ.sigma F).image f := by
    intro A ha
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    obtain ⟨⟨x,y⟩,hp',heq⟩ := mem_image.mp (mem_filter.mp hi).1
    obtain ⟨hx,hy⟩ := mem_product.mp hp'
    exact mem_image.mpr ⟨⟨i,x.1,y.1⟩,mem_sigma.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_image_of_mem Prod.fst hx,mem_image_of_mem Prod.fst hy⟩⟩,heq⟩
  have hpoint (A : Finset V) :
      w A ≤ (1 / (D : ℝ) ^ A.card) * (p * D) ^ (c+1) := by
    unfold w
    split
    · next h =>
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity),← mul_pow]
      exact pow_le_pow_of_le_one (by positivity) hsmall h
    · positivity
  calc
    _ = ∑ A ∈ forbidden C hD c, w A := by
      exact sum_congr rfl fun A ha => (if_pos (forbidden_large C hD c A ha)).symm
    _ ≤ ∑ A ∈ (univ.sigma F).image f, w A :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hw _)
    _ ≤ ∑ r ∈ univ.sigma F, w (f r) := sum_image_le_of_nonneg (fun _ _ => hw _)
    _ ≤ ∑ _ : Fin s, (5 ^ c * (p * D) ^ (c+1)) := by
      rw [sum_sigma]
      refine sum_le_sum ?_
      intro i _
      have h := mul_le_mul_of_nonneg_right
        (pair_weight C hD hc (C.left i) (C.right i))
        (show 0 ≤ (p * D) ^ (c+1) by positivity)
      rw [sum_mul] at h
      exact le_trans (sum_le_sum (fun r _ => hpoint (r.1 ∪ r.2))) h
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

variable [Fintype V]

/-- Size bound with logarithmic power c+1, in the range pD ≤ 1 where
p = 2k/N. -/
theorem sharper_bound (hc : 2 ≤ c) (hck : c < k) (hkn : 2 * k ≤ Fintype.card V)
    (hsep : ∀ (K : Finset V) (χ : V → Fin c), K.card = k →
      C.eval (color χ) < C.eval (clique K))
    (hsmall : (2 * (k : ℝ) / Fintype.card V) * threshold (Fintype.card V) c ≤ 1) :
    (k : ℝ) / (5 ^ c * (2 * (k : ℝ) / Fintype.card V * threshold (Fintype.card V) c)
      ^ (c+1)) ≤ s := by
  have hk : 0 < k := by omega
  have hN : 1 < Fintype.card V := by omega
  have hD : 0 < threshold (Fintype.card V) c := threshold_pos hN (by omega)
  apply le_of_not_gt
  intro hlt
  rw [gt_iff_lt,lt_div_iff₀ (by positivity)] at hlt
  obtain ⟨K,hK,haf⟩ := avoids_weighted hk hkn (forbidden C hD c) (forbidden_large C hD c)
    (lt_of_le_of_lt (weighted_cost C hD hc _ (by positivity) hsmall) hlt)
  apply must_hit C hc hck hkn hsep hD _ K hK haf
  let D := threshold (Fintype.card V) c
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hl : (width (Fintype.card V) c : ℝ) ≤ (5 : ℝ)^c * D ^ (c+1) := by
    unfold width
    push_cast
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (pow_le_pow_right₀ hD1 (by omega)) (by positivity) (by positivity)
  apply width_budget hk (by omega) hl
  rw [mul_pow _ _ (c+1)] at hlt
  exact lt_of_eq_of_lt (by unfold D; ring) hlt

end
end Comparison.Direct
