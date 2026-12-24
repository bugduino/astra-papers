import BoxClosure
import Uniform532
import BalancedSigned
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

/-- Unproved geometric requirement for finite sums. -/
def ExactMoving : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ β : ℝ, 0 < β ∧ ∃ t₀ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h → ∀ t : ℕ, t₀ ≤ t → t ≤ Nat.sqrt h →
    let q := 2 ^ (2*h)
    ∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = 2*t →
    ∀ᶠ n : ℕ in atTop, ∀ x : ArrayOn L (Fin q),
      x ∈ {x | Arithmetic ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(β*t)⌋₊ x} →
      Certified t (tensorEntries x n) (((q : ℝ)^(-β*t))^n)

theorem ExactMoving.signed (h : ExactMoving) : SignedMoving := by
  intro A hA
  obtain ⟨β,hβ,t₀,h₀,H⟩ := h A hA
  refine ⟨β,hβ,t₀,h₀,?_⟩
  intro l hl t ht he q L fi de sz x hx
  filter_upwards [H l hl t ht he L sz] with n hn
  have E := from_exact (by positivity) hx hn
  rw [Fintype.card_fin] at E
  exact E

/-- Unproved geometric requirement for finite sums. -/
def ExactPerSplit : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∃ t₀ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h → ∀ t : ℕ, t₀ ≤ t → t ≤ Nat.sqrt h →
    let q := 2 ^ (2*h)
    ∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = 2*t →
    ∀ᶠ n : ℕ in atTop, ∀ x : ArrayOn L (Fin q),
      x ∈ (Joined ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(β*(2*t))⌋₊ (PerCut (allowance q β))) →
      Certified t (tensorEntries x n) (((q : ℝ)^(-β / width t))^n)

theorem ExactPerSplit.signed (h : ExactPerSplit) : SignedPerSplit := by
  intro A hA
  obtain ⟨β,hβ,h1,t₀,h₀,H⟩ := h A hA
  refine ⟨β,hβ,h1,t₀,h₀,?_⟩
  intro l hl t ht he q L fi de sz x hx
  filter_upwards [H l hl t ht he L sz] with n hn
  have E := from_exact (by positivity) hx hn
  rw [Fintype.card_fin] at E
  exact E

theorem combined (x : ExactMoving) (y : ExactPerSplit) :
    Goal532Uniform ∧ Goal532 ∧ Goal535 ∧ Goal539 ∧ Goal540Poly ∧ Absolute551 ∧ Goal551 ∧ Goal552 :=
  ⟨goal532Uniform_of_splits y.signed,goal532_of_splits y.signed,goal535_of_signed x.signed,
   goal539_of_splits y.signed,goal540Poly_of_splits y.signed,diagonal_of_signed x.signed,
   goal551_of_signed x.signed,goal552_of_signed x.signed⟩
end Candidate.Box
