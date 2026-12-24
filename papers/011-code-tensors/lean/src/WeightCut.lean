import TwoWeights
noncomputable section
namespace Candidate.Box
open Finset Filter
open scoped Classical ComplexConjugate

variable {ι : Type} [Fintype ι]

def keep (ι : Type) [Fintype ι] (p d : ℝ) :=
  univ.filter (fun s : ι → Bool => weight d 1 s ≤ weight p (1-p) s)

theorem weight_cut (ι : Type) [Fintype ι] {p d : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hd : 0 ≤ d) :
    (∑ s ∈ keep ι p d, weight d 1 s) +
    (∑ s ∈ (keep ι p d)ᶜ, weight p (1-p) s) ≤
    (Real.sqrt (p*d) + Real.sqrt (1-p))^Fintype.card ι := by
  rw [← geometric_sum ι hp hu hd, ← sum_add_sum_compl (keep ι p d)]
  apply add_le_add
  · apply sum_le_sum
    intro s hs
    have D := weight_nn hd zero_le_one s
    apply Real.le_sqrt D (mul_nonneg (weight_nn hp (sub_nonneg.mpr hu) s) D) |>.mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mem_filter.mp hs).2 D
  · apply sum_le_sum
    intro s hs
    have P := weight_nn hp (sub_nonneg.mpr hu) s
    apply Real.le_sqrt P (mul_nonneg P (weight_nn hd zero_le_one s)) |>.mpr
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ P
    exact (not_le.mp (fun h => (mem_compl.mp hs) (mem_filter.mpr ⟨mem_univ s,h⟩))).le

theorem two_errors {f d : ℝ} (hd : 0 ≤ d) (hu : f ≤ 1) (gap : d < f) :
    ∃ (k : ℕ) (ρ : ℝ), 0 < k ∧ 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (ι : Type) [Fintype ι],
      (∑ s ∈ keep ι (f^k) (d^k), weight (d^k) 1 s) ≤ ρ^Fintype.card ι ∧
      (∑ s ∈ (keep ι (f^k) (d^k))ᶜ, weight (f^k) (1-f^k) s) ≤ ρ^Fintype.card ι := by
  obtain ⟨k,hk,h⟩ := amplify hd hu gap
  refine ⟨k,_,hk,by positivity,h,?_⟩
  intro ι fi
  have P := pow_nonneg (hd.trans gap.le) k
  have U := pow_le_one₀ (hd.trans gap.le) hu (n := k)
  have D := pow_nonneg hd k
  have E := weight_cut ι P U D
  exact ⟨(le_add_of_nonneg_right (sum_nonneg fun s _ => weight_nn P (sub_nonneg.mpr U) s)).trans E,
    (le_add_of_nonneg_left (sum_nonneg fun s _ => weight_nn D zero_le_one s)).trans E⟩
end Candidate.Box
