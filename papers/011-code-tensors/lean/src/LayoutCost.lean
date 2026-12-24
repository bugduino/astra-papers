import RowLayout
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] {I : Finset R} {n r t : ℕ}

namespace Layout
variable (F : Layout I n r)

def splitArray (x : ArrayOn ↥Iᶜ A) := x ∘ F.pairs.symm

theorem split_mass (x : ArrayOn ↥Iᶜ A) :
    mass (F.splitArray x) = mass x :=
  Equiv.sum_comp F.pairs.symm (fun i => ‖x i‖^2)

omit [Fintype A] in
theorem split_read (x : ArrayOn ↥Iᶜ A) (y : R → A) :
    F.splitArray x (readRows F.L y,y ∘ F.J) = x (readRows Iᶜ y) := by
  rw [← F.pair_read y,splitArray,Function.comp_apply,F.pairs.symm_apply_apply]

def auxWeights (z : Fin n → A → ℂ) (i : ↥Iᶜ) : A → ℂ :=
  if h : i ∈ F.D then z (F.aux.symm ⟨i,h⟩) else 0

theorem tests (x : ArrayOn ↥Iᶜ A) (z : Fin n → A → ℂ) :
    rowTest (F.splitArray x) z =
    reindex F.mov.symm (stationary F.D (F.auxWeights z) x) := by
  funext y
  let e := F.aux.symm.arrowCongr (Equiv.refl A)
  rw [rowTest,reindex,stationary,← Equiv.sum_comp e.symm]
  apply sum_congr rfl
  intro b _
  rw [mul_comm]
  apply congrArg₂ (· * ·)
  · rw [smallWeight,← Equiv.prod_comp F.aux]
    apply prod_congr rfl
    intro i _
    simp [auxWeights,(F.aux i).property,e,Equiv.arrowCongr]
  · rfl

theorem split_cost (x : ArrayOn ↥Iᶜ A) (z : Fin n → A → ℂ) {s K : ℕ}
    (hx : x ∈ closure {x | Arithmetic s K x}) :
    rowTest (F.splitArray x) z ∈ closure {y | Arithmetic (3^n*s) K y} := by
  have E : F.D.card = n := by
    simpa using (Fintype.card_congr F.aux).symm
  have H := stationary_sums F.D (F.auxWeights z) s K hx
  rw [E] at H
  rw [F.tests]
  exact reindex_cost F.mov.symm _ _ H

end Layout
end Candidate
