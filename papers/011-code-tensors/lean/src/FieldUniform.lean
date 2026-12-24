import CodeFamily
noncomputable section
namespace Candidate
open Finset
open scoped Classical

/-- All field structures and evaluation points of the given size,
using the same constants. -/
def Goal532Uniform : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ h₀ : ℕ, 4 ≤ h₀ ∧
    ∀ h : ℕ, h₀ ≤ h →
    let d := 2 * Nat.sqrt h
    let q : ℕ := 2^(2*h)
    ∀ [F : Field (Fin q)] (e : Fin d ↪ Fin q),
    HalfComparison (@evaluationCode (Fin d) (Fin q) _ _ F _ (Nat.sqrt h) e (Fintype.card_fin _))
      ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*d)⌋₊ c ((q : ℝ)^(-c / Real.sqrt (Real.log d)))

theorem uniform_specializes (prior : Goal532Uniform) : Goal532 := by
  intro A hA
  obtain ⟨c,hc,h₀,h₄,H⟩ := prior A hA
  exact ⟨c,hc,h₀,h₄,fun h hh hp => @H h hh (alphabetField hp) (nodesFor h)⟩

end Candidate
