import FullCode

/-! Specializing the index set in the product comparison to the empty
set gives the full-code estimate, including for all word relabelings. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}

def toRest : R ≃ ↥(∅ : Finset R)ᶜ where
  toFun i := ⟨i,by simp⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype Q] in
theorem empty_contraction (C : HalfCode R Q r) :
    C.contract ∅ (pure (fun _ _ => 1)) = reindex toRest (codeArray C) := by
  ext1 a
  let b := a ∘ (toRest (R := R))
  have h := C.contract_eye ∅ b
  have E : readRows (∅ : Finset R)ᶜ b = a := rfl
  rw [E] at h
  have g : (fun c => Cut.eye (↥(∅ : Finset R) → Q) (readRows ∅ b,c)) =
      pure (fun _ _ => 1) := by
    funext c
    simp [Cut.eye,Subsingleton.elim (readRows ∅ b) c,pure]
  rw [g] at h
  exact h

theorem zero_to_full (C : HalfCode R Q r) {s L : ℕ} {ε : ℝ}
    (h : ∀ (u : ↥(∅ : Finset R) → Q → ℂ) (x : ArrayOn ↥(∅ : Finset R)ᶜ Q),
       x ∈ closure {z | Arithmetic s L z} →
       overlap (C.contract ∅ (pure u)) x ^ 2 ≤
       ε * mass (C.contract ∅ (pure u)) * mass x) : FullBound C s L ε := by
  intro x hx
  have H := h (fun _ _ => 1) _ (reindex_cost toRest s L hx)
  rw [empty_contraction] at H
  let e : (↥(∅ : Finset R)ᶜ → Q) ≃ (R → Q) :=
    Equiv.arrowCongr toRest.symm (Equiv.refl Q)
  have he (y : ArrayOn R Q) : mass (reindex toRest y) = mass y :=
    e.sum_comp (fun j => ‖y j‖^2)
  have oe (a b : ArrayOn R Q) : overlap (reindex toRest a) (reindex toRest b) = overlap a b :=
    e.sum_comp (fun j => ‖a j‖ * ‖b j‖)
  rw [he,he,oe] at H
  exact H

end Candidate
