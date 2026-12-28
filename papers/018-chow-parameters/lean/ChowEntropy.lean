import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi

/-! The diagonal second-moment calculation in the entropy lemma.
The finite history space has weight p, and b is the conditional bias.
Only normalization and centering are needed for the algebra. -/
namespace ChowEntropy
open Finset
noncomputable section
variable {Ω : Type} [Fintype Ω] {N : ℕ}

def monomial (b : Ω → ℝ) (s : Finset (Fin N)) (x : Fin N → Ω) : ℝ :=
  ∏ i, if i ∈ s then b (x i) else 1

theorem orthogonal (p b : Ω → ℝ) (hp : ∑ z, p z = 1) (hb : ∑ z, p z * b z = 0)
    (s t : Finset (Fin N)) :
    (∑ x : Fin N → Ω, (∏ i, p (x i)) * monomial b s x * monomial b t x) =
      if s = t then (∑ z, p z * (b z)^2)^s.card else 0 := by
  let f (i : Fin N) (z : Ω) :=
    p z * (if i ∈ s then b z else 1) * (if i ∈ t then b z else 1)
  have he : (∑ x : Fin N → Ω, (∏ i, p (x i)) * monomial b s x * monomial b t x) =
      ∏ i, ∑ z, f i z := by
    rw [Fintype.prod_sum (κ := fun _ => Ω) f]
    simp only [monomial, f, prod_mul_distrib]
  rw [he]
  split
  next h =>
    subst t
    have hh (i : Fin N) : (∑ z, f i z) =
        if i ∈ s then ∑ z, p z * (b z)^2 else 1 := by
      by_cases hi : i ∈ s <;> simp [f, hi, pow_two, mul_assoc, hp]
    simp only [hh]
    rw [Fintype.prod_ite_mem s (fun _ => ∑ z, p z * (b z)^2), prod_const]
  next h =>
    have hd : ∃ i, ¬(i ∈ s ↔ i ∈ t) := by
      by_contra hn
      exact h (Finset.ext fun i => Classical.byContradiction fun ht => hn ⟨i,ht⟩)
    obtain ⟨i, hi⟩ := hd
    apply prod_eq_zero (mem_univ i)
    by_cases h₁ : i ∈ s <;> by_cases h₂ : i ∈ t <;> simp_all [f]

theorem layer (p b : Ω → ℝ) (hp : ∑ z, p z = 1) (hb : ∑ z, p z * b z = 0)
    (k : ℕ) :
    (∑ x : Fin N → Ω, (∏ i, p (x i)) *
      (∑ s ∈ powersetCard k (univ : Finset (Fin N)), monomial b s x)^2) =
      (N.choose k : ℝ) * (∑ z, p z * (b z)^2)^k := by
  let A := powersetCard k (univ : Finset (Fin N))
  calc
    _ = ∑ s ∈ A, ∑ t ∈ A, ∑ x : Fin N → Ω,
          (∏ i, p (x i)) * monomial b s x * monomial b t x := by
        simp only [pow_two, A, ← mul_assoc, mul_sum, sum_mul]
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun s _ => sum_comm
    _ = ∑ _s ∈ A, (∑ z, p z * (b z)^2)^k := by
        refine sum_congr rfl fun s hs => ?_
        simp [orthogonal p b hp hb, hs, (mem_powersetCard.mp hs).2]
    _ = _ := by simp [A, card_powersetCard]
end
end ChowEntropy
