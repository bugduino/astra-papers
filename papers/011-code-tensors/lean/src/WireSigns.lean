import MaskedSigns
import Mathlib.Analysis.SpecificLimits.Normed
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {J : Type} [Fintype J] {L : J → Type} [∀ j, Fintype (L j)]

abbrev Flips (L : J → Type) := (Σ j, L j) → Bool

def unitSign (σ : Flips L) (x : ∀ j, L j) : ℂ :=
  ∏ j, if σ ⟨j,x j⟩ then (-1:ℂ) else 1

def toggle (a : Σ j, L j) : Equiv.Perm (Flips L) :=
  Equiv.piCongrRight fun b => if b = a then Equiv.swap true false else Equiv.refl _

omit [∀ j, Fintype (L j)] in
theorem sign_norm (σ : Flips L) (x : ∀ j, L j) : ‖unitSign σ x‖ = 1 := by
  rw [unitSign,norm_prod]
  apply prod_eq_one
  intro i _
  split <;> simp

omit [∀ j, Fintype (L j)] in
theorem sign_toggle (σ : Flips L) (x : ∀ j, L j) (j : J) (a : L j) :
    unitSign (toggle ⟨j,a⟩ σ) x = if x j = a then -unitSign σ x else unitSign σ x := by
  let v := fun (τ : Flips L) (i : J) => if τ ⟨i,x i⟩ then (-1:ℂ) else 1
  have E : ∏ i ∈ univ.erase j, v (toggle ⟨j,a⟩ σ) i = ∏ i ∈ univ.erase j, v σ i := by
    apply prod_congr rfl
    intro i hi
    have H : (⟨i,x i⟩ : Sigma L) ≠ ⟨j,a⟩ :=
      fun h => (mem_erase.mp hi).1 (congrArg Sigma.fst h)
    have G : toggle ⟨j,a⟩ σ ⟨i,x i⟩ = σ ⟨i,x i⟩ :=
      by simp [toggle,Equiv.piCongrRight,H]
    simp [v,G]
  have F : v (toggle ⟨j,a⟩ σ) j = if x j = a then -v σ j else v σ j := by
    by_cases h : x j = a
    · subst a
      cases H : σ ⟨j,x j⟩ <;> simp [v,toggle,Equiv.piCongrRight,H]
    · have H : (⟨j,x j⟩ : Sigma L) ≠ ⟨j,a⟩ := by simpa using h
      simp [v,toggle,Equiv.piCongrRight,h,H]
  change ∏ i, v (toggle ⟨j,a⟩ σ) i = if x j = a then -(∏ i, v σ i) else ∏ i, v σ i
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (v σ) (mem_univ j),E,F]
  split <;> simp
end Candidate.Box
