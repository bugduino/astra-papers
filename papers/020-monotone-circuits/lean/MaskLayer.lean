import MaskCost

/-! A choice of the thinning probabilities with one unit of slack
between the testing rate and the next sampling rate. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {x y r v t : ℝ} {j : ℕ}

structure Layer (x y r v t : ℝ) (j : ℕ) : Prop where
  cut : Cut r v t (x^144)⁻¹
  enough : (x^3)⁻¹ ≤ v
  tmin : (x^4)⁻¹ ≤ t
  test : Cut.test r v t (x^144)⁻¹ ≤ y⁻¹
  next : y^(3*j) ≤ v*y⁻¹*x^3

theorem layer (hx : 32 ≤ x) (hy : 32 ≤ y) (hyx : y ≤ x)
    (hr : 0 < r) (hr1 : r ≤ 1) (hj : y^(3*(j+1)) ≤ r*x^3) :
    ∃ v t, Layer x y r v t j := by
  let v := r/y^2
  let t := (r-v)/(1-v)
  have hp : 0 < x := by linarith
  have hp' : 0 < y := by linarith
  have hv : 0 < v := by unfold v; positivity
  have hv' : 2*v ≤ r := by
    unfold v
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hr.le
  have hv1 : v < 1 := by linarith
  have ht : r-v ≤ t := le_div_self (by linarith) (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hnext : y^(3*j) ≤ v*y⁻¹*x^3 := by
    rw [mul_add,mul_one,pow_add] at hj
    unfold v
    rw [← div_eq_mul_inv,div_right_comm,div_mul_eq_mul_div,div_mul_eq_mul_div,
      le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    linarith
  have hvt : (x^3)⁻¹ ≤ v := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    exact ((one_le_pow₀ (by linarith : 1 ≤ y)).trans hnext).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hv.le
        (inv_le_one_of_one_le₀ (by linarith))) (by positivity))
  have htt : (x^4)⁻¹ ≤ t :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide))).trans
      (hvt.trans (by linarith))
  have ht0 : 0 < t := by linarith
  have hpt : (x^144)⁻¹ < t :=
    lt_of_lt_of_le (one_div_lt_one_div_of_lt (by positivity)
      (by linarith [xp hx (show 4 < 144 by decide),show 0 < x^4 by positivity] :
        x^4 < x^144) |> (by simpa only [one_div] using ·)) htt
  refine ⟨v,t,⟨hr,hr1,hv,ht0,ht1,by positivity,hpt,?_,by linarith⟩,hvt,htt,?_,hnext⟩
  · unfold t; field_simp [(sub_pos.mpr hv1).ne']; ring
  have hq : (x^144)⁻¹/t ≤ (y^2)⁻¹ := by
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) htt).trans
    rw [div_inv_eq_mul,inv_mul_eq_div,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le hyx _) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith : 1 ≤ x) (by decide))
  have hv2 : v/r = (y^2)⁻¹ := by unfold v; field_simp; ring
  have ht2 : 2*(y^2)⁻¹ ≤ y⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold Cut.test
  linarith [mul_le_of_le_one_right (by positivity : 0 ≤ v/r)
    (show 1-(x^144)⁻¹/t ≤ 1 by linarith [show 0 < (x^144)⁻¹/t by positivity])]

theorem Layer.nn (h : Layer x y r v t j) :
    0 ≤ Cut.test r v t (x^144)⁻¹ :=
  add_nonneg (mul_nonneg h.cut.E0.le (sub_nonneg.mpr h.cut.W1.le)) h.cut.W0.le

end Comparison.Lifting
