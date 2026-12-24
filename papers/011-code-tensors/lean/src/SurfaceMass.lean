import Surface
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical
variable {I A T V X Y : Type} [Fintype I] [DecidableEq I]
  (L : T → I → V) (f : T → X → I → A) (g : V → Y → I → A) (D : Finset I)

variable [Fintype V] [Fintype T] [Fintype A] [DecidableEq A] [Zero A]
  [Fintype X] [Fintype Y]

instance : Fintype (Legal L f g) := by unfold Legal; infer_instance

def boundarySum (s : Legal L f g → ℂ) (p : Outside L → A) :=
  ∑ z, if outputs L f g z = p then s z else 0

omit [Fintype A] in
theorem signed_value (H : UniqueInputs L f g D) (s : Legal L f g → ℂ) (z : Legal L f g) :
    boundarySum L f g s (outputs L f g z) = s z := by
  simp [boundarySum,(output_injective L f g D H).eq_iff]

theorem signed_mass (H : UniqueInputs L f g D)
    (s : Legal L f g → ℂ) (hs : ∀ z, ‖s z‖ = 1) :
    mass (boundarySum L f g s) = (Fintype.card A : ℝ)^Fintype.card (Inputs L D) := by
  let W := univ.image (outputs L f g)
  have E : mass (boundarySum L f g s) = ∑ p ∈ W, ‖boundarySum L f g s p‖^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro p _ hp
    have H0 : boundarySum L f g s p = 0 := sum_eq_zero fun z hz =>
      if_neg (fun e => hp (mem_image.mpr ⟨z,hz,e⟩))
    simp [H0]
  have C := Fintype.card_congr (Equiv.ofBijective _ (input_bijective L f g D H))
  rw [Fintype.card_fun] at C
  unfold W at E
  rw [E,sum_image (output_injective L f g D H).injOn]
  simp [signed_value L f g D H,hs,C]

end Candidate.Row.Net
