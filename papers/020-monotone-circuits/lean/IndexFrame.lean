import DepthRates
import FragMaskPost

/-! Common choices of posteriors and mask schedules for both lifts. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical

structure Frame (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (N K : ℕ)
    (m a ξ ν : ℝ) : Prop where
  post : ∀ (T : Finset V) (Y : Law (V → B)),
    Local (Fintype.card B/exp (m^(-ν))) Y T → fail (m^(-ξ)) (Post N (m^(-ξ)) Y T) ≤ 1/4
  plans : ∀ R G : ℝ, m^a ≤ R → Fintype.card B/exp (m^(-ν)) ≤ G → G ≤ Fintype.card B →
    ∀ t₀ : ℕ, m^(a/2) ≤ t₀ → t₀ ≤ N →
      Plans V B N R (m^(-ξ)) G (2*m^(-3*a/8)) K t₀ ⌈max (m^(a/8)) ((t₀:ℝ)/m^(a/2))⌉₊

def Frames (D a : ℝ) :=
  ∃ (K : ℕ) (ξ ν τ : ℝ), 0 < K ∧ 0 < ξ ∧ ξ < a/192 ∧ 0 < ν ∧ ν < a/192 ∧ 0 < τ ∧ τ < ξ ∧
    ∀ᶠ m : ℝ in atTop, ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B]
      [DecidableEq B] [Nonempty B], ∀ N : ℕ, Fintype.card V ≤ N → m ≤ N → (N:ℝ) ≤ m^D →
        2 ≤ Fintype.card B → Fintype.card B ≤ m^τ → Frame V B N K m a ξ ν

end Comparison.Lifting
