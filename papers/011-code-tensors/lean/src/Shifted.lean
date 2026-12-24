import Leibniz

/-! Expand the actual code polynomial at an arbitrary point. We work
over complex scalars, without requiring the point to be positive. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [DecidableEq Q]

theorem mark_eq (a b : R → Q) (S : Finset R) :
    mark S a = label b ↔ S = univ ∧ a = b := by
  constructor
  · intro h
    have H (i : R) : i ∈ S ∧ a i = b i := by
      have ha := DFunLike.congr_fun h (i,b i)
      simpa [mark_apply,mark_full] using ha
    exact ⟨eq_univ_of_forall (fun i => (H i).1),funext fun i => (H i).2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def wordPoly (a : R → Q) (x : R → Q → ℂ) : Poly (R × Q) :=
  ∏ i, (X (i,a i) + C (x i (a i)))

theorem word_coeff (a b : R → Q) (x : R → Q → ℂ) :
    measured (wordPoly a x) b = if a = b then 1 else 0 := by
  rw [measured,wordPoly,prod_add,coeff_sum]
  have E (S : Finset R) :
      ∏ i ∈ S, (X (i,a i) : Poly (R × Q)) = monomial (mark S a) 1 := by
    simp [mark,monomial_sum_index,X]
  have H (S : Finset R) :
      coeff (label b) ((∏ i ∈ S, X (i,a i)) * ∏ i ∈ univ \ S, C (x i (a i))) =
        (∏ i ∈ univ \ S, x i (a i)) * if S = univ ∧ a = b then 1 else 0 := by
    rw [E,mul_comm,← map_prod,coeff_C_mul,coeff_monomial]
    simp only [mark_eq]
  rw [sum_eq_single_of_mem univ (by simp)]
  · rw [H]; simp
  · intro S _ hs
    simp [H,hs]

theorem label_ne_zero [Nonempty R] (a : R → Q) : label a ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty R›
  have E := DFunLike.congr_fun h (i,a i)
  simp [mark_full] at E

theorem increment_coeff [Nonempty R] (p : Poly (R × Q)) :
    measured (p - C (constantCoeff p)) = measured p := by
  ext1 a
  simp [measured, coeff_sub,coeff_C,(label_ne_zero a).symm]

namespace HalfCode
variable {r : ℕ} (D : HalfCode R Q r) (I : Finset R)

def shifted (u : I → Q → ℂ) (x : ↥Iᶜ → Q → ℂ) : Poly (↥Iᶜ × Q) :=
  ∑ w : ↥D.words, C (pure u (D.read I w)) * wordPoly (D.read Iᶜ w) x

theorem shifted_coeff (u : I → Q → ℂ) (x : ↥Iᶜ → Q → ℂ) :
    measured (D.shifted I u x) = D.contract I (pure u) := by
  ext1 a
  rw [measured,shifted,coeff_sum,contract]
  apply sum_congr rfl
  intro w _
  rw [coeff_C_mul,← measured,word_coeff,mul_ite,mul_one,mul_zero]

end HalfCode
end Candidate
