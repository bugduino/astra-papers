import WireMass
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {J : Type} [Fintype J] {L : J → Type} [∀ j, Fintype (L j)]
  {P E : Type} [AddCommGroup P] [Fintype P] [Fintype E]

def boundary (w : E → (∀ j, L j) → P) (f : P → ℂ) (a : P) (σ : Flips L) (y : E) :=
  ∑ x, unitSign σ x * f (a + w y x)

theorem boundary_average (w : E → (∀ j, L j) → P) (f : P → ℂ) :
    (∑ a, ∑ σ, mass (boundary w f a σ)) =
      (Fintype.card (Flips L) : ℝ) *
      (Fintype.card E * (Fintype.card (∀ j, L j) * mass f)) := by
  have H (a : P) (y : E) : (∑ σ, ‖boundary w f a σ y‖^2) = Fintype.card (Flips L) *
      ∑ x, ‖f (a + w y x)‖^2 := signs_average (fun x => f (a+w y x))
  have D (a : P) : (∑ σ, mass (boundary w f a σ)) =
      Fintype.card (Flips L) * ∑ y, ∑ x, ‖f (a + w y x)‖^2 := by
    simp only [mass]
    rw [sum_comm]
    simp_rw [H,← mul_sum]
  have F (y : E) (x : ∀ j, L j) : (∑ a, ‖f (a + w y x)‖^2) = mass f :=
    Equiv.sum_comp (Equiv.addRight (w y x)) (fun a => ‖f a‖^2)
  simp_rw [D,← mul_sum]
  rw [sum_comm]
  congr 1
  have K (y : E) : (∑ a, ∑ x, ‖f (a+w y x)‖^2) =
      Fintype.card (∀ j, L j) * mass f := by
    rw [sum_comm]
    simp [F]
  simp [K]

theorem boundary_choice (w : E → (∀ j, L j) → P) (f g : P → ℂ) {ε : ℝ}
    (h : mass (f-g) ≤ ε * mass f) :
    ∃ (a : P) (σ : Flips L), mass (boundary w f a σ - boundary w g a σ) ≤
      ε * mass (boundary w f a σ) := by
  have B (a : P) (σ : Flips L) :
      boundary w f a σ - boundary w g a σ = boundary w (f-g) a σ := by
    funext y
    simp [boundary,mul_sub,sum_sub_distrib]
  by_contra! contra
  have Z := sum_lt_sum_of_nonempty univ_nonempty (fun a _ =>
    sum_lt_sum_of_nonempty univ_nonempty (fun σ _ => contra a σ))
  simp only [B,← mul_sum,boundary_average] at Z
  apply (not_le_of_gt Z)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

end Candidate.Box
