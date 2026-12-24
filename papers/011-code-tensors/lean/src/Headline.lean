import PaperClaims
noncomputable section
namespace Candidate
open Finset
open scoped Classical

/-- The two inequalities of Theorem 1.1, with a single constant and
common thresholds. We square both sides and multiply through by the
masses, so zero inputs and zero weights are also allowed. -/
def ProductWeights : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ t₀ h₀ : ℕ, 2 ≤ t₀ ∧
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    ∀ (C : HalfCode (Fin (2*r)) (Fin q) r) (t : ℕ) (I : Finset (Fin (2*r))),
       t₀ ≤ t → I.card + t = r →
       (∀ (u : ↥I → Fin q → ℂ) (x : ArrayOn ↥Iᶜ (Fin q)),
         x ∈ closure {z | Arithmetic ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*t)⌋₊ z} →
         overlap (C.contract I (pure u)) x ^ 2 ≤
          (q : ℝ)^(-2*c*t) * mass (C.contract I (pure u)) * mass x) ∧
       ProjectedComparison C I ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*t)⌋₊ ⌊(q : ℝ)^c⌋₊
         ((q : ℝ)^((-2*c) / Real.sqrt (Real.log (2*t))))

theorem product_weights (a : Goal535) (b : Goal539) : ProductWeights := by
  intro A hA
  obtain ⟨p,hp,u,l,_,ar⟩ := a A hA
  obtain ⟨q,hq,v,k,hv,mix⟩ := b A hA
  let c := min (p/2) q
  have hc : 0 < c := lt_min (by positivity) hq
  have ca : c ≤ p/2 := min_le_left _ _
  have cm : c ≤ q := min_le_right _ _
  refine ⟨c,hc,max u v,max l k,by omega,?_⟩
  intro h hh r Q C t I ht hi
  have base : (1:ℝ) ≤ Q := by
    exact_mod_cast one_le_pow₀ (n := 2*h) (by decide : (1:ℕ) ≤ 2)
  have increase (z : ℝ) (hz : c ≤ z) :
      ⌊(Q : ℝ)^(c*t)⌋₊ ≤ ⌊(Q : ℝ)^(z*t)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le base
      (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)))
  constructor
  · intro w x hx
    have H := ar h (by omega) C t I (by omega) hi w x
      (arith_enlarge (le_refl _) (increase p (by linarith)) hx)
    apply H.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le base
        (mul_le_mul_of_nonneg_right (by linarith : -p ≤ -2*c) (Nat.cast_nonneg _)))
        (mass_nn _)) (mass_nn _)
  · intro w x hx
    have H := mix h (by omega) C t I (by omega) hi w x
      (enlarge_joined (le_refl _) (increase q cm)
        (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le base cm)) hx)
    apply H.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le base
        (div_le_div_of_nonneg_right (by linarith : -2*q ≤ -2*c) (Real.sqrt_nonneg _)))
        (mass_nn _)) (mass_nn _)

/-- Theorem 1.1 and the even-length form of Theorem 1.2. The hypotheses
are the signed estimates proved in the written argument in Sections 2–4. -/
theorem headline (a : SignedMoving) (b : SignedPerSplit) : ProductWeights ∧ AbsoluteCuts :=
  ⟨product_weights (goal535_of_signed a) (goal539_of_splits b), absoluteCuts_of_signed b⟩
end Candidate
