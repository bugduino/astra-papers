import RealError
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical

open Box
variable {I A T V : Type} [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [Fintype A]
  [DecidableEq A] [AddCommGroup A]

def Preserves (L : T → I → V) (N : ℕ) (u v : (I → A) → ℂ) :=
  ∀ (U : (T → I → A) → ℂ) (ε : ℝ),
    mass (ideal u - U) ≤ ε * mass (ideal u : (T → I → A) → ℂ) →
    ∃ (z : (T → I → A) × (V → I → A)) (σ : Flips (fun _ : T × I => A)),
      let B := boundary (L := fun _ : T × I => A) (wire L) (idealNet u v) z σ
      let C := boundary (L := fun _ : T × I => A) (wire L) (Box.attach U (ideal v)) z σ
      mass B = (Fintype.card A : ℝ)^N ∧ mass (B-C) ≤ ε * (Fintype.card A : ℝ)^N

theorem preserves {X Y : Type} [Fintype X] [Fintype Y] (L : T → I → V)
    (F : X → I → A) (G : Y → I → A)
    (D : Finset I) (u v : (I → A) → ℂ)
    (hl : ∀ i, Function.Injective (fun t => L t i))
    (hu : On F u) (hv : On G v)
    (H : ∀ (a : T → I → A) (b : V → I → A),
      UniqueInputs L (fun t x => F x - a t) (fun w y => G y - b w) D) :
    Preserves L (Fintype.card (Inputs L D)) u v :=
  boundary_error L F G D u v hl hu hv H
end Candidate.Row.Net
