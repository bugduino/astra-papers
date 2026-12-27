import Agreement.Moment
import Agreement.Rows
import Mathlib.Analysis.MeanInequalities

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n r : ℕ}

theorem rpow_average {q : ℝ} (hq : 0 < q) (hn : 0 < (n:ℝ)) (a : Fin n → ℝ) :
    q ^ ((∑ i, a i) / (n:ℝ)) ≤ ∑ i, (n:ℝ)⁻¹ * q ^ a i := by
  have hw : (∑ _i : Fin n, (n:ℝ)⁻¹) = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin n => (n:ℝ)⁻¹)
    (fun i => q ^ a i) (fun _ _ => by positivity) hw (fun i _ => by positivity)
  rw [div_eq_mul_inv,sum_mul,Real.rpow_sum_of_pos hq]
  simp_rw [Real.rpow_mul hq.le]
  exact h

theorem row_average (W : Submodule F (Mat F n)) (C : Arrows F r n) (hn : 0 < (n:ℝ)) :
    Q F ^ (finrank F (rowSlice W C)) * Q F ^ (-((r:ℝ)*finrank F W / n)) ≤
      ∑ i, (n:ℝ)⁻¹ * (Q F ^ (n*finrank F ((rowSpace W i).comap C)) *
        Q F ^ (-((r:ℝ)*finrank F (rowSpace W i)))) := by
  have hq := field_gt F
  have pq : 0 < Q F := by linarith
  let a (i : Fin n) : ℝ :=
    (n:ℝ)*finrank F ((rowSpace W i).comap C) - r*(finrank F (rowSpace W i):ℝ)
  refine le_trans ?_ ((rpow_average pq hn a).trans ?_)
  · rw [← Real.rpow_natCast (Q F) (finrank F (rowSlice W C))]
    rw [← Real.rpow_add pq]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    unfold a
    rw [sum_sub_distrib,← mul_sum,← mul_sum,← Nat.cast_sum (s := univ) (f := fun i => finrank F (rowSpace W i)),row_total,
      sub_div,mul_div_cancel_left₀ _ hn.ne',sub_eq_add_neg]
    gcongr
    exact_mod_cast slice_bound W C
  · apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    unfold a
    rw [sub_eq_add_neg,Real.rpow_add pq,← Nat.cast_mul,Real.rpow_natCast]

theorem fixed_average [Fintype (Arrows F r n)] (T : Submodule F (Col F n)) :
    (∑ C ∈ univ.filter (fun C : Arrows F r n => Function.Injective C),
      Q F ^ (n*finrank F (T.comap C)) * Q F ^ (-((r:ℝ)*finrank F T))) ≤
      (r+1:ℝ)*4 * Q F ^ (r*n) := by
  have hq := field_gt F
  have pq : 0 < Q F := by linarith
  have h : (∑ C ∈ univ.filter (fun C : Arrows F r n => Function.Injective C),
        Q F ^ (n*finrank F (T.comap C))) ≤
        (r+1:ℝ)*(4 * Q F ^ (r*n + r*finrank F T)) := by
    unfold Q
    exact_mod_cast inverse_moment (r:=r) T
  rw [← sum_mul,Real.rpow_neg pq.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  rw [← Nat.cast_mul,Real.rpow_natCast]
  rw [pow_add] at h
  convert h using 1
  ring

/-- Count all possible rows simultaneously, with no row independence assumption. -/
theorem slices [Fintype (Arrows F r n)] (W : Submodule F (Mat F n)) (hn : 0 < (n:ℝ)) :
    (∑ C ∈ univ.filter (fun C : Arrows F r n => Function.Injective C),
        Q F ^ (finrank F (rowSlice W C))) ≤
      ((r:ℝ)+1)*4* Q F ^ (r*n) * Q F ^ ((r:ℝ)*finrank F W/n) := by
  have hq := field_gt F
  have pq : 0 < Q F := by linarith
  rw [← div_le_iff₀ (by positivity), div_eq_mul_inv,← Real.rpow_neg pq.le,sum_mul]
  refine (sum_le_sum (fun C _ => row_average W C hn)).trans ?_
  rw [sum_comm]
  have hw : (∑ _i : Fin n, (n:ℝ)⁻¹) = 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
  have h := sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
      mul_le_mul_of_nonneg_left (fixed_average (r:=r) (rowSpace W i))
        (show 0 ≤ (n:ℝ)⁻¹ by positivity))
  rw [← sum_mul,hw,one_mul] at h
  simp_rw [mul_sum] at h
  exact h
end
end Agreement
