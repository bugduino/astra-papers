import SparsePlan

/-! The exchange condition yields both the KL minimum and the
pointwise tests that carry the avoidance hypothesis to observations. -/
noncomputable section
namespace Sparse
open Finset
open Real (log)
variable {V : Type*} [Fintype V] {μ : Law (Finset V)} {π τ : Matrix V}
  {b : Finset V → ℝ}

theorem Plan.exists_row (h : Plan μ π) (y) (hy : 0 < μ.mass y) :
    ∃ x, 0 < π y x := by
  by_contra! hh
  have hn := sum_nonpos (s := univ) (fun x _ => hh x)
  rw [h.row] at hn
  exact (not_le_of_gt hy) hn

theorem Plan.exists_col (_h : Plan μ π) (x) (hx : 0 < col π x) :
    ∃ y, 0 < π y x := by
  by_contra! hh
  exact (not_le_of_gt hx) (sum_nonpos (fun y _ => hh y))

theorem Plan.le_row (h : Plan μ π) (y x) : π y x ≤ μ.mass y := by
  rw [← h.row]
  exact single_le_sum (fun x _ => h.nn y x) (mem_univ x)

theorem Plan.sub_of_pos (h : Plan μ π) {y x} (hp : 0 < π y x) : x ⊆ y := by
  by_contra hn
  exact hp.ne' (h.sub y x hn)

theorem density_nn (h : Plan μ π) (hb : ∀ x, 0 < b x) (x) :
    0 ≤ density b π x := div_nonneg (h.col_nn x) (hb x).le

theorem density_pos (h : Plan μ π) (hb : ∀ x, 0 < b x) {y x} (hp : 0 < π y x) :
    0 < density b π x := div_pos (hp.trans_le (h.le_col y x)) (hb x)

theorem density_anti (h : Plan μ π) (hb : ∀ x, 0 < b x) (ho : Optimal b π)
    {x z} (hz : z ⊆ x) : density b π x ≤ density b π z := by
  rcases (h.col_nn x).eq_or_lt with he | hp
  · simpa only [density,← he,zero_div] using density_nn h hb z
  · obtain ⟨y,hy⟩ := h.exists_col x hp
    exact ho _ _ _ hy (hz.trans (h.sub_of_pos hy))

theorem density_eq (h : Plan μ π) (hb : ∀ x, 0 < b x) (ho : Optimal b π)
    {x y} (hp : 0 < π y x) : density b π x = density b π y :=
  le_antisymm (ho _ _ _ hp (Subset.refl _)) (density_anti h hb ho (h.sub_of_pos hp))

theorem density_support (h : Plan μ π) (h' : Plan μ τ) (hb : ∀ x, 0 < b x)
    (ho : Optimal b π) {x} (hx : 0 < col τ x) : 0 < col π x := by
  obtain ⟨y,hy⟩ := h'.exists_col x hx
  obtain ⟨z,hz⟩ := h.exists_row y (hy.trans_le (h'.le_row y x))
  have hh := (density_pos h hb hz).trans_le (ho _ _ _ hz (h'.sub_of_pos hy))
  unfold density at hh
  simpa only [zero_mul] using (lt_div_iff₀ (hb x)).mp hh

theorem tangent_kl {r t b : ℝ} (hb : 0 < b) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hs : 0 < t → 0 < r) :
    t*log (r/b) + (t-r) ≤ t*log (t/b) := by
  rcases ht.eq_or_lt with he | hp
  · rw [← he,zero_mul,zero_mul]
    linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos (hs hp) hp)
  rw [Real.log_div (hs hp).ne' hp.ne'] at hh
  have he := mul_le_mul_of_nonneg_right hh hp.le
  rw [sub_mul (_ / t),div_mul_cancel₀ _ hp.ne'] at he
  rw [Real.log_div (hs hp).ne' hb.ne',Real.log_div hp.ne' hb.ne']
  linarith

theorem optimal_kl (h : Plan μ π) (h' : Plan μ τ) (hb : ∀ x, 0 < b x)
    (ho : Optimal b π) : kl (col π) b ≤ kl (col τ) b := by
  have he : kl (col π) b = ∑ y, μ.mass y * log (density b π y) := by
    unfold kl col
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← h.row,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    change π y x * log (density b π x) = _
    rcases (h.nn y x).eq_or_lt with he | hp
    · simp [← he]
    · rw [density_eq h hb ho hp]
  calc
    _ ≤ ∑ x, col τ x * log (density b π x) := by
      rw [he]
      unfold col
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← h'.row,sum_mul]
      refine sum_le_sum fun x _ => ?_
      rcases (h'.nn y x).eq_or_lt with he | hp
      · simp [← he]
      obtain ⟨z,hz⟩ := h.exists_row y (hp.trans_le (h'.le_row _ _))
      have hy : 0 < density b π y := by rw [← density_eq h hb ho hz]; exact density_pos h hb hz
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hy
        (density_anti h hb ho (h'.sub_of_pos hp))) hp.le
    _ = ∑ x, (col τ x * log (density b π x) + (col τ x - col π x)) := by
      rw [sum_add_distrib,sum_sub_distrib,h'.col_sum,h.col_sum,sub_self,add_zero]
    _ ≤ _ := sum_le_sum fun x _ =>
      tangent_kl (hb x) (h.col_nn x) (h'.col_nn x) (density_support h h' hb ho)

variable [DecidableEq V]
theorem empty_kl (μ : Law (Finset V)) :
    kl (col (emptyPlan μ)) b = -log (b ∅) := by
  have hh (x : Finset V) : col (emptyPlan μ) x = if x = ∅ then 1 else 0 := by
    by_cases h : x = ∅ <;> simp [col,emptyPlan,h,μ.mass_sum]
  unfold kl
  simp only [hh]
  rw [sum_eq_single ∅]
  · simp [one_div]
  · intro x _ h; simp [h]
  · simp

theorem optimal_base (h : Plan μ π) (ho : Optimal (Frag.ber (1/2)) π) :
    kl (col π) (Frag.ber (1/2)) ≤ (Fintype.card V : ℝ) * log 2 := by
  have hb (x : Finset V) : 0 < Frag.ber (1/2) x := by unfold Frag.ber; positivity
  apply (optimal_kl h (empty_plan μ) hb ho).trans
  rw [empty_kl,Frag.ber,card_empty,pow_zero,one_mul,Nat.sub_zero,
      show (1 - 1/2 : ℝ) = 2⁻¹ by norm_num,Real.log_pow,Real.log_inv]
  exact le_of_eq (by ring)

def ratio (f : Finset V → ℝ) (F x : Finset V) := f (x ∪ F) / f x

theorem ratio_le (h : Plan μ π) (hb : ∀ x, 0 < b x) (ho : Optimal b π) (F x) :
    0 ≤ ratio (density b π) F x ∧ ratio (density b π) F x ≤ 1 := by
  unfold ratio
  refine ⟨div_nonneg (density_nn h hb _) (density_nn h hb _),?_⟩
  rcases (density_nn h hb x).eq_or_lt with he | hp
  · rw [← he,div_zero]; norm_num
  rw [div_le_iff₀ hp,one_mul]
  exact density_anti h hb ho subset_union_left

theorem ratio_eq (h : Plan μ π) (hb : ∀ x, 0 < b x) (ho : Optimal b π)
    {x y F} (hp : 0 < π y x) (hF : F ⊆ y) :
    ratio (density b π) F x = 1 := by
  apply le_antisymm (ratio_le h hb ho _ _).2
  rw [ratio,le_div_iff₀ (density_pos h hb hp),one_mul]
  exact ho _ _ _ hp (union_subset (h.sub_of_pos hp) hF)

theorem tilt_cancel (h : Plan μ π) (hb : ∀ x, 0 < b x) (ho : Optimal b π) (F x) :
    col π x * ratio (density b π) F x = b x * density b π (x ∪ F) := by
  unfold ratio
  rcases (density_nn h hb x).eq_or_lt with he | hp
  · have hh : density b π (x ∪ F) = 0 := le_antisymm
      ((density_anti h hb ho subset_union_left).trans he.ge) (density_nn h hb _)
    simp [hh]
  · have he : col π x = b x * density b π x := (mul_div_cancel₀ _ (hb x).ne').symm
    rw [he,mul_assoc,mul_div_cancel₀ _ hp.ne']

end Sparse
