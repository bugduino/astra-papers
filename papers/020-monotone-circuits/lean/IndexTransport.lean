import IndexDepth

/-! Interface between finite restorations and the two uniform theorems. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical

def Transports (D a ξ ν τ : ℝ) :=
  ∀ᶠ m : ℕ in atTop, ∀ n b : ℕ, 1 ≤ n → (↑(n*m):ℝ) ≤ (m:ℝ)^D →
    2 ≤ b → (b:ℝ) ≤ (m:ℝ)^τ →
    ∀ (B : Type) [Fintype B] [Nonempty B], Fintype.card B = b →
      let x := (m:ℝ)^(a/192)
      let G := (b:ℝ)/exp ((m:ℝ)^(-ν))
      let r := (m:ℝ)^(-ξ)
      Restore (Fin n) (Fin m) B ((m:ℝ)^(2*a)) ((m:ℝ)^a) G r
        ((1-3*a)*log m) (x^24)⁻¹ (debit x) ∧
      ∀ w : ℕ, 0 < w → w ≤ n →
        Switch (Fin n) (Fin m) B ((m:ℝ)^(2*a)) ((m:ℝ)^a)
          (b/(1+(x^6)⁻¹)) G r (colWidth w x) (switchWidth w x) (fixedWidth w x)

def FromFrames :=
  ∀ {D a ξ ν τ : ℝ} {K : ℕ}, 1 ≤ D → 0 < a → a < 1/8 → 0 < K →
    0 < ξ → ξ < a/192 → 0 < ν → ν < a/192 → 0 < τ → τ < ξ →
    (∀ᶠ m : ℝ in atTop, ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B]
      [DecidableEq B] [Nonempty B], ∀ N : ℕ, Fintype.card V ≤ N → m ≤ N → (N:ℝ) ≤ m^D →
        2 ≤ Fintype.card B → Fintype.card B ≤ m^τ → Frame V B N K m a ξ ν) →
    Transports D a ξ ν τ

end Comparison.Lifting
