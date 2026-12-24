import WireAverage
import TileApprox
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {A B : Type} [Fintype A] [Fintype B] {ι : Type} [Fintype ι]

def attach (v : A → ℂ) (b : B → ℂ) (x : A × B) := v x.1 * b x.2

theorem attach_mass (v : A → ℂ) (b : B → ℂ) :
    mass (attach v b) = mass v * mass b := by
  simp only [mass,attach,Fintype.sum_prod_type,norm_mul,mul_pow,← mul_sum,← sum_mul]

theorem attach_error {v z : A → ℂ} {ε : ℝ} (hv : mass v = 1)
    (h : mass (v-z) ≤ ε) (b : B → ℂ) :
    mass (attach v b - attach z b) ≤ ε * mass (attach v b) := by
  have E : attach v b - attach z b = attach (v-z) b := by
    funext y
    simp [attach,sub_mul]
  rw [E,attach_mass,attach_mass,hv,one_mul]
  exact mul_le_mul_of_nonneg_right h (mass_nn _)

theorem ideal_mass (ι : Type) [Fintype ι] {v : A → ℂ} (hv : mass v = 1) :
    mass (ideal v : (ι → A) → ℂ) = 1 := by
  have E := Fintype.prod_sum (κ := fun _ : ι => A) (fun _ a => ‖v a‖^2)
  unfold mass at hv
  simp only [hv,prod_const,one_pow] at E
  simpa only [ideal,mass,norm_prod,prod_pow] using E.symm

variable [AddCommGroup A] [AddCommGroup B]
  {J : Type} [Fintype J] {L : J → Type} [∀ j, Fintype (L j)]

theorem relative_error {E : Type} {v z : A → ℂ} {ε : ℝ} (hv : mass v = 1)
    (h : mass (v-z) ≤ ε) (b : B → ℂ) (w : E → (∀ j, L j) → A × B) [Fintype E] :
    ∃ (a : A × B) (σ : Flips L),
      mass (boundary w (attach v b) a σ - boundary w (attach z b) a σ) ≤
      ε * mass (boundary w (attach v b) a σ) :=
  boundary_choice _ _ _ (attach_error hv h b)
end Candidate.Box
