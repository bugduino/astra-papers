import Detector
noncomputable section
namespace Candidate
open Finset
open scoped Classical InnerProductSpace ComplexConjugate
variable {X : Type} [Fintype X]

def complexify (X : Type) [Fintype X] : EuclideanSpace ℝ X →ₗ[ℝ] (X → ℂ) where
  toFun x i := x i
  map_add' x y := by ext1 i; simp
  map_smul' c x := by ext1 i; simp [Complex.real_smul]

theorem real_mass (x : EuclideanSpace ℝ X) : mass (complexify X x) = ‖x‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro i _
  exact congrArg (fun t : ℝ => t^2) (Complex.norm_real (x i))

theorem real_cross (x y : EuclideanSpace ℝ X) :
    ‖cross (complexify X x) (complexify X y)‖ ^ 2 = ⟪x,y⟫_ℝ^2 := by
  have E : cross (complexify X x) (complexify X y) = (⟪x,y⟫_ℝ : ℂ) := by
    rw [cross,PiLp.inner_apply,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    change conj (x i : ℂ) * (y i : ℂ) = _
    simp [mul_comm]
  rw [E,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem detect_span (x : EuclideanSpace ℝ X) (W : Submodule ℂ (X → ℂ))
    {η : ℝ} (hn : 0 ≤ η) (hη : η < 1) (hx : x ≠ 0)
    (test : ∀ y ∈ W, ‖cross (complexify X x) y‖^2 ≤ η * mass (complexify X x) * mass y) :
    ∃ u : EuclideanSpace ℝ X, ‖u‖ = 1 ∧ Real.sqrt ((1-η)*‖x‖^2) ≤ ⟪x,u⟫_ℝ ∧
        (∀ y, complexify X y ∈ W → ⟪y,u⟫_ℝ = 0) ∧
        ∀ y z : EuclideanSpace ℝ X, complexify X z ∈ W → |⟪y,u⟫_ℝ| ≤ ‖y-z‖ := by
  let V := (W.restrictScalars ℝ).comap (complexify X)
  apply detector x V hn hη hx
  intro y hy
  have E := test (complexify X y) hy
  rw [real_cross,real_mass,real_mass] at E
  exact E
end Candidate
