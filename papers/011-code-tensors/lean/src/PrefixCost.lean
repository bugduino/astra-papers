import Branch
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate Classical
variable {Q A : Type} [Fintype Q] [Fintype A] {n b : ℕ}

variable [DecidableEq Q]

def Budget (p : Law) (b : ℕ) (κ : ℝ) :
    (n : ℕ) → {A : Type} → [Fintype A] → Input Q A n → Prop
  | 0,_,_,_ => True
  | n+1,_,_,U => Budget p b κ n (deferRow U) ∧
    ∀ (D : sample Q n → Q × Q → ℂ) (hp : ∀ h, Letter.IsProj (D h)),
      (∀ h, mass (D h) ≤ b) →
      mass ((Reject.history (fun k => Letter.projector (D k) (hp k))).cut
        (branch p (plain p) (deferRow U))) ≤ κ

theorem chain_error {s t u : ℂ} {n : ℕ} {a b c κ : ℝ} (hk : 0 ≤ κ)
    (h₁ : b ≤ a) (h₂ : c ≤ b) (h : ‖s-t‖^2 ≤ n * κ * (a-b))
    (h' : ‖t-u‖^2 ≤ κ * (b-c)) :
    ‖s-u‖^2 ≤ ((n+1 : ℕ) : ℝ) * κ * (a-c) := by
  have E := two_cs h h' (by positivity) (sub_nonneg.mpr h₁) hk (sub_nonneg.mpr h₂)
  have T : ‖s-u‖ ≤ ‖s-t‖ + ‖t-u‖ := by simpa using norm_add_le (s-t) (t-u)
  refine (pow_le_pow_left₀ (norm_nonneg _) T 2).trans (E.trans (le_of_eq ?_))
  push_cast
  ring


end Candidate.Mask
