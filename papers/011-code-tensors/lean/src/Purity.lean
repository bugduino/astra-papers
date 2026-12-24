import FourLinear
import Gram

/-! The two pairings put the contracted index on different sides of
the flattening. The all-equal correction instead fixes it to a letter. -/
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate

variable {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q] [DecidableEq Q]

def traceSq (M : X → Y → ℂ) : ℂ :=
  ∑ i, ∑ k, ∑ j, ∑ l, M i j * conj (M k j) * M k l * conj (M i l)

theorem trace_energy (M : X → Y → ℂ) :
    traceSq M = (mass (gramRows (fun z : X × Y => M z.1 z.2)) : ℂ) := by
  rw [← cross_self, cross,Fintype.sum_prod_type,traceSq]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rw [mul_comm]
  unfold gramRows
  rw [map_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [map_mul,starRingEnd_self_apply]
  ring

variable (p : Law) (M : X → Y → Q → ℂ)

omit [DecidableEq Q] in
theorem paired_first :
    (∑ i, ∑ k, ∑ j, ∑ l, ∑ a, ∑ c, M i j a * conj (M k j a) * M k l c * conj (M i l c)) =
      traceSq (fun (i : X) (b : Y × Q) => M i b.1 b.2) := by
  simp only [traceSq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

omit [DecidableEq Q] in
theorem paired_second :
    (∑ i, ∑ k, ∑ j, ∑ l, ∑ a, ∑ c, M i j a * conj (M k j c) * M k l c * conj (M i l a)) =
      traceSq (fun (b : X × Q) (j : Y) => M b.1 j b.2) := by
  simp only [traceSq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]

omit [DecidableEq Q] in
theorem paired_pin (z : ℂ) :
    (∑ i, ∑ k, ∑ j, ∑ l, z * ∑ a, M i j a * conj (M k j a) * M k l a * conj (M i l a)) =
      z * ∑ a, traceSq (fun i j => M i j a) := by
  simp only [← mul_sum,traceSq]
  congr 1
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

theorem trace_recurrence :
    mean p (fun ω => traceSq (fun i j => read p ω (M i j))) =
      traceSq (fun (i : X) (b : Y × Q) => M i b.1 b.2) +
      traceSq (fun (b : X × Q) (j : Y) => M b.1 j b.2) +
      ((p.θ : ℂ)⁻¹ - 2) * ∑ a, traceSq (fun i j => M i j a) := by
  rw [← paired_first M,← paired_second M,← paired_pin M]
  unfold traceSq
  simp_rw [mean_sum, pair_formula, sum_add_distrib]

end Candidate.Mask
