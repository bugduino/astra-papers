import SparseIndexStop

/-! Counting completions of the fixed patterns on both sides gives the
claimed cost in bits, including the coefficient of Bob's deficiency. -/
noncomputable section
namespace Sparse.Index
open Finset Real
open scoped Classical
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  {R z : ℝ} {X A : Finset (I → M)} {Y B : Finset (I × M → Bool)}
  {T F : Finset (I × M)}

theorem log_capacity (hm : 0 < (Fintype.card M:ℝ)) (h : A.Nonempty)
    (hf : ∀ x ∈ A, F ⊆ Frag.pointers x) :
    log A.card + F.card*log (Fintype.card M) ≤ Fintype.card I*log (Fintype.card M) := by
  obtain ⟨x,hx⟩ := h
  have hh := Frag.pointer_count F x (hf x hx)
  rw [Fintype.card_fun] at hh
  have hc : A.card * Fintype.card M ^ F.card ≤ Fintype.card M ^ Fintype.card I :=
    (Nat.mul_le_mul_right _ (card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _,hf y hy⟩)).trans hh
  have hc' : (A.card:ℝ) * (Fintype.card M:ℝ) ^ F.card ≤ (Fintype.card M:ℝ)^Fintype.card I :=
    by exact_mod_cast hc
  have hl := log_le_log (mul_pos (card_pos' ⟨x,hx⟩) (by positivity)) hc'
  rw [log_mul (card_pos' ⟨x,hx⟩).ne' (by positivity),log_pow,log_pow] at hl
  exact hl

theorem Valid.capacities (v : Valid X Y A B T F) (hm : 0 < (Fintype.card M:ℝ)) :
    log A.card + F.card*log (Fintype.card M) ≤ Fintype.card I*log (Fintype.card M) ∧
    log B.card + T.card*log 2 ≤ Fintype.card I*(Fintype.card M:ℝ)*log 2 := by
  constructor
  · exact log_capacity hm v.neA (fun x hx => by rw [←v.ptr x hx]; exact inter_subset_left)
  · obtain ⟨w,hw⟩ := v.neB
    have hh := log_capacity (F:=Comparison.record T w) (M:=Bool) (by norm_num) v.neB
      (fun y hy => (Comparison.record_iff T y w).mpr (v.bit y hy w hw))
    simpa [Comparison.card_record] using hh

def cost (η R : ℝ) (X : Finset (I → M)) (Y : Finset (I × M → Bool)) :=
  (Fintype.card I * logb 2 (Fintype.card M) - logb 2 X.card) +
    logb 2 (1+1/R) / η *
      ((Fintype.card I:ℝ)*Fintype.card M - logb 2 Y.card)

theorem Best.cost_le (h : Best R (charge R z) X Y A B T F) (v : Valid X Y A B T F)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hm : 0 < (Fintype.card M:ℝ))
    (hR : 0 < R) (hz : 1/2 < z) :
    F.card*logb 2 (Fintype.card M/R) ≤ cost (logb 2 (2*z)) R X Y := by
  obtain ⟨hx,hy⟩ := v.capacities hm
  have hinit := h _ _ _ _ (initial hX hY)
  simp only [score,card_empty,Nat.cast_zero,zero_mul,add_zero] at hinit
  have hc := mul_le_mul_of_nonneg_left hy (charge_pos hR hz).le
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have he : logb 2 (1+1/R) / logb 2 (2*z) = charge R z := by
    rw [logb,logb,div_div_div_cancel_right₀ h2.ne',charge]
  rw [cost,he]
  simp only [logb,log_div hm.ne' hR.ne']
  apply le_of_mul_le_mul_right _ h2
  simp only [add_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ h2.ne']
  linarith

end Sparse.Index
