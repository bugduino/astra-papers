import LetterMatrix
import SparseDraw

/-! Acting on the remaining array by the orthogonal projection before
the independent draw is exactly contraction by the projected vector. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate Classical
variable {Q A H : Type} [Fintype Q] [Fintype A] [Fintype H]

theorem Letter.adjoint {D : Q × Q → ℂ} (hd : IsProj D) (x y : Q → ℂ) :
    cross x (y - act D y) = cross (x - act D x) y := by
  let P : Reject Q := ⟨act D,hd⟩
  have E := P.clean x y
  have F := P.clean y x
  rw [cross_adjoint, cross_adjoint (P.keep y)] at F
  exact E.trans ((starRingEnd ℂ).injective F.symm)

def Draw.tensor (Z : Draw Q H) : Draw (Q × A) (H × A) where
  run x p := Z.run (fun i => x (i,p.2)) p.1
  iso x y := by
    simp only [cross,Fintype.sum_prod_type]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun a _ => Z.iso (fun i => x (i,a)) (fun i => y (i,a))

namespace Mask
variable [DecidableEq Q] (p : Law)

def stepDraw : Draw (H × (Q × A)) (H × ((Q → Fin 5) × A)) :=
  Draw.history fun _ => (sparse p).tensor

def adjusted (D : Q × Q → ℂ) (ω : Q → Fin 5) :=
  let v := fun i => draw p (ω i)
  v - Letter.act D v

theorem step_eval (D : H → Q × Q → ℂ) (hp : ∀ h, Letter.IsProj (D h))
    (x : H × (Q × A) → ℂ) (h : H) (ω : Q → Fin 5) (a : A) :
    (stepDraw p).run ((Reject.history (fun k => Letter.projector (D k) (hp k))).keep x)
      (h,ω,a) =
      (Real.sqrt (prob p ω) : ℂ) * cross (adjusted p (D h) ω) (fun i => x (h,i,a)) := by
  simp only [stepDraw,Draw.history,Draw.tensor,sparse_contraction]
  exact congrArg ((Real.sqrt (prob p ω) : ℂ) * ·)
    (Letter.adjoint (hp h) (fun i => draw p (ω i)) (fun i => x (h,i,a)))

end Mask
end Candidate
