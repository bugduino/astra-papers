import ThreeSlices

/- Real algebra at the end of the generating function argument.
   The projection estimates and attainment of a maximum are hypotheses. -/
namespace ThreeSlices
open Finset
theorem transform (x : ℝ) (hx : 0 ≤ x) :
    let c := (1+x^2)/2
    let v := x/c
    0 < c ∧ 0 ≤ v ∧ v ≤ 1 ∧ c*((1+v)/2) = ((1+x)/2)^2 := by
  dsimp
  have hc : 0 < (1+x^2)/2 := by positivity
  refine ⟨hc,by positivity, (div_le_iff₀ hc).mpr ?_, ?_⟩
  · nlinarith [sq_nonneg (x-1)]
  · field_simp
    ring

theorem pivot_average {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι)
    (f g : ι → ℝ) (c : ℝ) (hg : g z = 1)
    (h : ∀ i, i ≠ z → f i ≤ c * g i) :
    ∑ i, f i ≤ c * ∑ i, g i + (f z - c) := by
  rw [mul_sum, ← sum_erase_add _ _ (mem_univ z), ← sum_erase_add _ (fun i => c*g i) (mem_univ z), hg]
  have hl := sum_le_sum (s := univ.erase z) (fun i hi => h i (mem_erase.mp hi).1)
  linarith

theorem maximum_step (M R S p c h : ℝ)
    (hm : 1 ≤ M) (hr : R ≤ M) (hs : S ≤ M)
    (hc : 0 < c) (hp : 0 ≤ p) (hph : p ≤ h) (hh : 0 < h)
    (recurrence : (c*h)*M^2 ≤ c*(h*R) + p*(c*S-c)) :
    M = 1 := by
  have bound : p*(S-1) ≤ h*(M-1) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hs 1) hp).trans
      (mul_le_mul_of_nonneg_right hph (sub_nonneg.mpr hm))
  have hsq : M^2 ≤ 2*M-1 := by
    apply le_of_mul_le_mul_left _ (mul_pos hc hh)
    linarith only [recurrence, mul_le_mul_of_nonneg_left bound hc.le,
      mul_le_mul_of_nonneg_left hr (mul_pos hc hh).le]
  nlinarith [sq_nonneg (M-1)]
end ThreeSlices
