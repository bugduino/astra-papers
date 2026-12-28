import DepthBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform settings for the small-mask tests. -/
noncomputable section
namespace Frag
open Comparison.Depth Filter

def weakRate (m δ : ℝ) := Real.exp (-(Real.log 2)*m^(-δ))

def WeakUniform (d ω : ℝ) :=
  ∃ (u : ℕ) (δ₀ : ℝ), 0 < u ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℝ in atTop,
      ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Nonempty B],
        Fintype.card V ≤ m^d → Fintype.card B ≤ m^(ω/2) →
          ∀ p : ℝ, 0 ≤ p → p ≤ m^(-ω) →
            WeakTest V B u ⌈m^δ⌉₊ (weakRate m δ) p ε

def ThinUniform (d ω : ℝ) :=
  ∃ ξmax : ℝ, 0 < ξmax ∧ ∀ ξ : ℝ, 0 < ξ → ξ < ξmax →
    ∃ τ : ℝ, 0 < τ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℝ in atTop,
      ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Nonempty B],
        Fintype.card V ≤ m^d → 2 ≤ Fintype.card B → Fintype.card B ≤ m^τ →
          ∀ p : ℝ, 0 ≤ p → p ≤ m^(-ω) → ∀ L : ℕ, m^ω ≤ L →
            ∀ c : ℝ, 0 < c → Real.log c ≤ L*m^(-ω) →
              ∃ u k a, WeakTest V B u k a p ε ∧
                ThinCost B u k L (m^(-ξ)) c (m^(-ω)) ε a

end Frag
