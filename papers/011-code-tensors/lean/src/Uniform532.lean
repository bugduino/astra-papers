import WordOverlap
noncomputable section
namespace Candidate
open Finset
open scoped Classical

theorem goal532Uniform_of_splits (prior : SignedPerSplit) : Goal532Uniform := by
  intro A hA
  obtain ⟨β,hβ,_,t₀,h₀,H⟩ := prior A hA
  refine ⟨β,hβ,max (max h₀ 4) (t₀*t₀),by omega,?_⟩
  intro h hh d q F e
  let C := @evaluationCode (Fin d) (Fin q) _ _ F _ (Nat.sqrt h) e (Fintype.card_fin _)
  have ht : t₀ ≤ Nat.sqrt h := Nat.le_sqrt.mpr (by omega)
  intro y hy
  apply PartialCap.cross_code _ C
  have K := H h (by omega) (Nat.sqrt h) ht le_rfl (Fin d) (Fintype.card_fin _) y
  have hy' : y ∈ closure (Joined ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(β*(2*↑(Nat.sqrt h)))⌋₊
      (PerCut (allowance q β))) := by
    unfold d at hy
    simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hy
    exact hy
  specialize K hy'
  rw [Fintype.card_fin]
  unfold d
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply signed_to_partial (h := h) (by omega) le_rfl C.size y _ K
  exact mul_nonneg (by positivity) (mass_nn _)

theorem goal532_of_splits (prior : SignedPerSplit) : Goal532 :=
  uniform_specializes (goal532Uniform_of_splits prior)
end Candidate
