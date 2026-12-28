import SparseIndexState

/-! The two stopping conditions at a maximizing rectangle. The coefficient
on Bob's deficiency exactly cancels the cost of splitting Alice by the
intersection with a newly fixed set of cells. -/
noncomputable section
namespace Sparse.Index
open Finset Real
open scoped Classical
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  {R c z : ℝ} {X A A' : Finset (I → M)} {Y B B' : Finset (I × M → Bool)}
  {T F C : Finset (I × M)}

def charge (R z : ℝ) := log (1+1/R) / log (2*z)

theorem charge_pos (hR : 0 < R) (hz : 1/2 < z) : 0 < charge R z :=
  div_pos (log_pos (lt_add_of_pos_right _ (by positivity))) (log_pos (by linarith))

theorem charge_eq (R : ℝ) (hz : 1/2 < z) :
    charge R z * (log 2 + log z) = log (1+1/R) := by
  rw [←log_mul (by norm_num) (by linarith : z ≠ 0),charge]
  exact div_mul_cancel₀ _ (log_pos (by linarith : 1 < 2*z)).ne'

omit [Fintype M] in
theorem Best.no_bits (h : Best R (charge R z) X Y A B T F) (v : Valid X Y A B T F)
    (hR : 0 < R) (hz : 1/2 < z) (hd : Disjoint C T) (hb : B' ⊆ B)
    (hnb : B'.Nonempty) (hbit : ∀ y ∈ B', ∀ y' ∈ B', ∀ i ∈ C, y i = y' i) :
    (B'.card:ℝ) / B.card ≤ z^C.card := by
  obtain ⟨G,hg,A',ha,hna,hsize,hptr⟩ := pointer_class A v.neA C hR
  have h' := v.step ha hb hna hnb hptr hbit
  have hcost := h.budget v hd hg h'
  have ha' := Real.log_le_log (mul_pos (card_pos' v.neA) (by positivity)) hsize
  rw [log_mul (card_pos' v.neA).ne' (by positivity),log_div (by positivity) (by positivity),
    log_inv,log_pow,log_pow] at ha'
  have hz' : 0 < z := by linarith
  apply (Real.log_le_log_iff (div_pos (card_pos' hnb) (card_pos' v.neB)) (by positivity)).mp
  rw [log_div (card_pos' hnb).ne' (card_pos' v.neB).ne',log_pow]
  apply le_of_mul_le_mul_left _ (charge_pos hR hz)
  linarith [congrArg (fun x => (C.card:ℝ)*x) (charge_eq R hz)]

theorem Best.pattern (h : Best R (charge R z) X Y A B T F) (v : Valid X Y A B T F)
    (hR : 0 < R) (hz : 1/2 < z) : Comparison.Pattern z⁻¹ (unif B v.neB) T := by
  intro C hd w
  rw [unif_mass,inv_pow,inv_inv]
  let B' := B.filter (fun y => ∀ i ∈ C, y i = w i)
  by_cases he : B'.Nonempty
  · exact h.no_bits v hR hz hd (filter_subset _ _) he
      (fun _ hy _ hy' i hi => ((mem_filter.mp hy).2 i hi).trans ((mem_filter.mp hy').2 i hi).symm)
  · change (B'.card:ℝ) / B.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_div]
    exact pow_nonneg (by linarith) _

def row (T : Finset (I × M)) (x : I → M) := Frag.pointers x \ T

theorem Best.spread (h : Best R c X Y A B T F) (v : Valid X Y A B T F)
    (hR : 0 < R) (hc : 0 ≤ c) {L : ℝ} (hL : 0 < L) (hl : L ≤ R) :
    Frag.Cap L (unif A v.neA).wt (row T) := by
  apply Frag.cap_of_mass (unif A v.neA).nn
  intro C
  rw [unif_mass]
  let A' := A.filter (fun x => C ⊆ row T x)
  by_cases he : A'.Nonempty
  · obtain ⟨x,hx⟩ := he
    have hd : Disjoint C T := disjoint_sdiff.symm.mono_left (mem_filter.mp hx).2
    have hh := h.no_pointer v hR hc hd (filter_subset _ _) (show A'.Nonempty from ⟨x,hx⟩)
      (fun _ hy => (mem_filter.mp hy).2.trans sdiff_subset)
    refine hh.trans ?_
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hL.le hl _)
  · change (A'.card:ℝ) / A.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_div]
    positivity

end Sparse.Index
