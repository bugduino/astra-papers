import RealMatch
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical
variable {I A T V X Y : Type}
  [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [Fintype A]
  [DecidableEq A] [AddCommGroup A] [Fintype X] [Fintype Y]
  (L : T → I → V) (F : X → I → A) (G : Y → I → A)
  (D : Finset I) (u v : (I → A) → ℂ)
  (hl : ∀ i, Function.Injective (fun t => L t i))
  (hu : On F u) (hv : On G v)
  (H : ∀ (a : T → I → A) (b : V → I → A),
    UniqueInputs L (fun t x => F x - a t) (fun w y => G y - b w) D)

open Box

def idealNet (u v : (I → A) → ℂ) : ((T → I → A) × (V → I → A)) → ℂ :=
  attach (ideal u) (ideal v)

include hl hu hv H in
theorem boundary_mass (z : (T → I → A) × (V → I → A)) (σ : Flips (fun _ : T × I => A)) :
    mass (boundary (L := fun _ : T × I => A) (wire L) (idealNet u v) z σ) =
      (Fintype.card A : ℝ)^Fintype.card (Inputs L D) := by
  have E := attaches hu hv z
  have K := H z.1 z.2
  unfold idealNet
  rw [real_boundary _ _ _ _ _ _ _ hl K E]
  exact signed_mass _ _ _ _ K _ (factor_norm _ _ _ _ _ _ E)

include hl hu hv H in
theorem boundary_error (U : (T → I → A) → ℂ) (ε : ℝ)
    (h : mass (ideal u - U) ≤ ε * mass (ideal u : (T → I → A) → ℂ)) :
    ∃ (z : (T → I → A) × (V → I → A)) (σ : Flips (fun _ : T × I => A)),
      let B := boundary (L := fun _ : T × I => A) (wire L) (idealNet u v) z σ
      let C := boundary (L := fun _ : T × I => A) (wire L) (attach U (ideal v)) z σ
      mass B = (Fintype.card A : ℝ)^Fintype.card (Inputs L D) ∧
      mass (B-C) ≤ ε * (Fintype.card A : ℝ)^Fintype.card (Inputs L D) := by
  let W := (ideal v : (V → I → A) → ℂ)
  have E : mass (idealNet u v - attach U W) ≤ ε * mass (idealNet (T:=T) (V:=V) u v) := by
    have Q : idealNet u v - attach U W = attach (ideal u - U) W := by
      funext y
      simp [idealNet,W,Box.attach,sub_mul]
    rw [Q,idealNet,attach_mass,attach_mass,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (mass_nn _)
  obtain ⟨z,σ,hz⟩ := boundary_choice (L := fun _ : T × I => A) (wire L) _ _ E
  have K := boundary_mass L F G D u v hl hu hv H z σ
  exact ⟨z,σ,K,hz.trans_eq (congrArg (ε * ·) K)⟩

end Candidate.Row.Net
