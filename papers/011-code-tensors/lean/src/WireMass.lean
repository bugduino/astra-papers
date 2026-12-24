import WireSigns
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {J : Type} [Fintype J] {L : J → Type} [∀ j, Fintype (L j)]

theorem wire_orth (f : (∀ j, L j) → ℂ) (x y : ∀ j, L j) (ne : x ≠ y) :
    cross (fun σ => unitSign σ x * f x) (fun σ => unitSign σ y * f y) = 0 := by
  obtain ⟨j,h⟩ := Function.ne_iff.mp ne
  let v (σ : Flips L) := conj (unitSign σ x * f x) * (unitSign σ y * f y)
  let e := toggle ⟨j,x j⟩
  have E (σ) : v (e σ) = -v σ := by
    simp only [v,e,sign_toggle,if_neg (Ne.symm h),if_true,neg_mul,map_neg]
  have F := Equiv.sum_comp e v
  simp_rw [E,sum_neg_distrib] at F
  change ∑ σ, v σ = 0
  exact (mul_eq_zero.mp (show (2:ℂ) * ∑ σ, v σ = 0 by
    rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact F)).resolve_left two_ne_zero

theorem signs_average (f : (∀ j, L j) → ℂ) :
    (∑ σ : Flips L, ‖∑ x, unitSign σ x * f x‖^2) = Fintype.card (Flips L) * mass f := by
  have E := mass_orth (fun x σ => unitSign σ x * f x) (wire_orth f)
  change mass (fun σ => ∑ x, unitSign σ x * f x) = _
  rw [E]
  simp [mass,norm_mul,sign_norm,mul_sum]
end Candidate.Box
