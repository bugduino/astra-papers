import Fibers

/-! Stage 551. Normalized rectangular compression and comparison.
Arrays are indexed by (column,row), i.e. (omitted tuple, retained tuple).
In this file G is the normalized compression B*X / |T|. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate

namespace Cut
variable {A T B : Type} [Fintype A] [Fintype T] [Fintype B] [Nonempty T]
variable (C : Cut A T B)

def liftCols (x : A × A → ℂ) (p : A × B) : ℂ :=
  C.up (fun a => x (p.1,a)) p.2

def compressCols (x : A × B → ℂ) (p : A × A) : ℂ :=
  C.compress (fun b => x (p.1,b)) p.2

def projectCols (x : A × B → ℂ) := C.liftCols (C.compressCols x)

variable [DecidableEq A]

def eye (A : Type) [DecidableEq A] (p : A × A) : ℂ := if p.1 = p.2 then 1 else 0

def indicator : A × B → ℂ := C.liftCols (eye A)

omit [Fintype T] [Fintype A] [Fintype B] [Nonempty T] [DecidableEq A] in
theorem recover (z : A × A → ℂ) (a b : A) (t : T) : C.liftCols z (a,C.encode (b,t)) = z (a,b) :=
  C.up_on _ _ _

omit [Fintype A] [Fintype B] [DecidableEq A] in
theorem right_inverse (z : A × A → ℂ) : C.compressCols (C.liftCols z) = z := by
  ext1 p
  exact congrFun (C.compress_up (fun a => z (p.1,a))) _

omit [Fintype A] [Fintype B] in
theorem recover_code : C.compressCols C.indicator = eye A :=
  C.right_inverse _

omit [Fintype T] [Fintype A] [Fintype B] [Nonempty T] [DecidableEq A] in
theorem lift_sub (x y : A × A → ℂ) :
    C.liftCols (x-y) = C.liftCols x - C.liftCols y := by
  funext p
  obtain ⟨a,b⟩ := p
  by_cases h : ∃ q, C.encode q = b
  · obtain ⟨⟨c,t⟩,rfl⟩ := h
    simp [C.recover]
  · simp [liftCols, C.up_off _ h]

omit [Nonempty T] [DecidableEq A] in
theorem lift_mass (z : A × A → ℂ) :
    mass (C.liftCols z) = (Fintype.card T : ℝ) * mass z := by
  rw [mass_prod, mass_prod z, mul_sum]
  exact sum_congr rfl fun a _ => C.up_mass (fun b => z (a,b))

omit [Nonempty T] [DecidableEq A] in
theorem lift_overlap (x y : A × A → ℂ) :
    overlap (C.liftCols x) (C.liftCols y) = (Fintype.card T : ℝ) * overlap x y := by
  unfold overlap
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := A) (α₂ := A), mul_sum]
  exact sum_congr rfl fun a _ => C.up_overlap (fun b => x (a,b)) (fun b => y (a,b))

omit [Nonempty T] in
theorem exact_error (x : A × B → ℂ) :
    mass (C.indicator - C.projectCols x) =
    (Fintype.card T : ℝ) * mass (eye A - C.compressCols x) := by
  rw [indicator, projectCols, ← lift_sub, lift_mass]

omit [Nonempty T] in
theorem exact_diagonal (x : A × B → ℂ) :
    overlap C.indicator (C.projectCols x) =
      (Fintype.card T : ℝ) * ∑ a, ‖C.compressCols x (a,a)‖ := by
  rw [indicator, projectCols, lift_overlap]
  simp [overlap, Fintype.sum_prod_type, eye, apply_ite norm, ite_mul]

theorem mass_eye (A : Type) [Fintype A] [DecidableEq A] :
    mass (eye A) = (Fintype.card A : ℝ) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  simp [eye, apply_ite norm, ite_pow]

theorem diagonal_transfer (x : A × B → ℂ) (ε : ℝ)
    (bound : overlap C.indicator (C.projectCols x) ^ 2 ≤
      ε * mass C.indicator * mass (C.projectCols x)) :
    (∑ a, ‖C.compressCols x (a,a)‖)^2 ≤ ε * (Fintype.card A : ℝ) * mass (C.compressCols x) := by
  rw [exact_diagonal, mul_pow, indicator, projectCols, lift_mass, mass_eye, lift_mass] at bound
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (Fintype.card T : ℝ)^2 by positivity)
  exact bound.trans (le_of_eq (by ring))

theorem compression_error (x : A × B → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (bound : overlap C.indicator (C.projectCols x) ^ 2 ≤
      ε * mass C.indicator * mass (C.projectCols x)) :
    (1-ε) * (Fintype.card A : ℝ) ≤ mass (eye A - C.compressCols x) := by
  rw [← mass_eye]
  apply residual hε
  apply (pow_le_pow_left₀ (norm_nonneg _) (cross_le _ _) 2).trans
  have diag := C.diagonal_transfer x ε bound
  rw [mass_eye]
  convert diag using 2
  simp [overlap, Fintype.sum_prod_type, eye, apply_ite norm, ite_mul]

end Cut
end Candidate
