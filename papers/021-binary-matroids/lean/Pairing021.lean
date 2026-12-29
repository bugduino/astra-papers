import Core021

namespace StrictRank
open Finset Matrix
open scoped Matrix
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Lemma 4.1 for any upper bound u on the maximum entry norm. -/
theorem score_bound (R Y P : Matrix α α ℝ)
    (hR : Rᵀ*R = (Fintype.card α : ℝ) • (1 : Matrix α α ℝ))
    (h u : ℝ) (hh : 0 ≤ h) (hb : ∀ i j, |Y i j| ≤ h) (hu : ∀ i j, |P i j| ≤ u) :
    (score R Y P)^2 ≤ ((mask Y P).rank : ℝ) * (Fintype.card α : ℝ)^3 * h^2 * u^2 := by
  let G := mask Y P
  let D := (Fintype.card α : ℝ)
  have he (i j : α) : (G i j)^2 ≤ (h*u)^2 := by
    have upper : |G i j| ≤ h*u := by
      change |Y i j * P i j| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hb _ _) (hu i j) (abs_nonneg _) hh
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) upper 2
  have eng : (∑ i, ∑ j, (G i j)^2) ≤ D*(D*(h*u)^2) := by
    apply (sum_le_sum (s:=univ) (fun i _ =>
      sum_le_sum (s:=univ) (fun j _ => he i j))).trans
    simp [D]
  have hpair : (score R Y P)^2 ≤ (G.rank : ℝ) * (D * (D*(D*(h*u)^2))) :=
    (hadamardPairing R G D hR).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left eng (by unfold D; positivity)) (by positivity))
  apply hpair.trans
  change _ ≤ (G.rank : ℝ) * D^3 * h^2 * u^2
  exact le_of_eq (by ring)
end StrictRank
