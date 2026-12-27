import Agreement.Exponent
namespace Agreement
noncomputable section
open Filter
open scoped Topology

/-- The matching worker exponents, expressed for any positive count between
the two bounds. The multiplicative constant can depend on fixed success. -/
theorem worker_limit (F : Type) [Field F] (N B M W : ℕ → ℕ) {β C : ℝ}
    (hn : Tendsto N atTop atTop) (hb : Tendsto B atTop atTop) (hm : Tendsto M atTop atTop)
    (ratio : Tendsto (fun i => Real.log (B i) / Real.log (N i)) atTop (𝓝 β))
    (hc : 0 < C) (bounds : ∀ᶠ i in atTop, N i = M i * B i ∧
      (ordinaryRank F (N i):ℝ) ≤ C * W i * ordinaryRank F (B i) ∧ W i ≤ ordinaryRank F (M i)) :
    Tendsto (fun i => Real.log (W i) / Real.log (N i)) atTop (𝓝 ((1-β)*exponent F)) := by
  let R (i : ℕ) := Real.log (N i)
  have rate : Tendsto R atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hC : Tendsto (fun i => Real.log C / R i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop rate
  have lower := (((exponent_limit F).comp hn).sub ((exponent_limit F).comp hb |>.mul ratio)).sub hC
  have upper := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub ratio).mul ((exponent_limit F).comp hm)
  rw [show exponent F - exponent F * β - 0 = (1-β)*exponent F by ring] at lower
  have event := (bounds.and (hn.eventually (eventually_ge_atTop 2))).and
    ((hb.eventually (eventually_ge_atTop 2)).and (hm.eventually (eventually_ge_atTop 2)))
  have cmp : ∀ᶠ i in atTop,
      rankRatio F (N i) - rankRatio F (B i) * (Real.log (B i)/R i) - Real.log C/R i
        ≤ Real.log (W i) / R i ∧
      Real.log (W i) / R i ≤ (1-Real.log (B i)/R i) * rankRatio F (M i) := by
    filter_upwards [event] with i h
    obtain ⟨⟨⟨eq,lo,hi⟩,ni⟩,bi,mi⟩ := h
    have n : (1:ℝ) < N i := by exact_mod_cast (show 1 < N i from ni)
    have b : (1:ℝ) < B i := by exact_mod_cast (show 1 < B i from bi)
    have m : (1:ℝ) < M i := by exact_mod_cast (show 1 < M i from mi)
    have pn := Real.log_pos n
    have pb := Real.log_pos b
    have pm := Real.log_pos m
    have rn : (0:ℝ) < ordinaryRank F (N i) := by exact_mod_cast rank_pos F (n:=N i) (by omega)
    have rb : (0:ℝ) < ordinaryRank F (B i) := by exact_mod_cast rank_pos F (n:=B i) (by omega)
    have wp : 0 < (W i:ℝ) := by
      by_contra! h
      have hw := le_antisymm h (Nat.cast_nonneg (W i))
      rw [hw,mul_zero,zero_mul] at lo
      exact (not_le_of_gt rn) lo
    have he : Real.log (N i) = Real.log (M i) + Real.log (B i) := by
      rw [eq,Nat.cast_mul,Real.log_mul (by linarith : (M i:ℝ) ≠ 0) (by linarith : (B i:ℝ) ≠ 0)]
    unfold rankRatio R
    constructor
    · have h' := Real.log_le_log rn lo
      rw [Real.log_mul (by positivity) rb.ne',Real.log_mul hc.ne' wp.ne'] at h'
      rw [div_mul_div_cancel₀ pb.ne',← sub_div,← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) pn.le
    · have h' := Real.log_le_log wp (Nat.cast_le.mpr hi)
      refine le_trans (div_le_div_of_nonneg_right h' pn.le) (le_of_eq ?_)
      rw [show 1-Real.log (B i)/Real.log (N i) = Real.log (M i)/Real.log (N i) by
        apply (eq_div_iff pn.ne').mpr; rw [sub_mul,one_mul,div_mul_cancel₀ _ pn.ne']; linarith]
      field_simp
      ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    (cmp.mono (fun _ h => h.1)) (cmp.mono (fun _ h => h.2))
/-- A positive logarithmic growth rate forces divergence. -/
theorem grow_of_ratio (N B : ℕ → ℕ) {β : ℝ} (hn : Tendsto N atTop atTop)
    (pos : 0 < β) (ratio : Tendsto (fun i => Real.log (B i) / Real.log (N i)) atTop (𝓝 β)) :
    Tendsto B atTop atTop := by
  have rate : Tendsto (fun i => Real.log (N i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have lg : Tendsto (fun i => Real.log (B i)) atTop atTop := by
    refine (ratio.pos_mul_atTop pos rate).congr' ?_
    filter_upwards [rate.eventually (eventually_gt_atTop 0)] with i hi
    exact div_mul_cancel₀ _ hi.ne'
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  refine tendsto_atTop_mono' atTop ?_ lg
  filter_upwards with i
  by_cases e : B i = 0
  · simp [e]
  · have h : (0:ℝ) < B i := by exact_mod_cast Nat.pos_of_ne_zero e
    linarith [Real.log_le_sub_one_of_pos h]

/-- Exponent comparison under the paper's growth hypotheses. -/
theorem growing_blocks (F : Type) [Field F] (N B M W : ℕ → ℕ) {β C : ℝ}
    (hn : Tendsto N atTop atTop) (pos : 0 < β) (lt : β < 1)
    (ratio : Tendsto (fun i => Real.log (B i) / Real.log (N i)) atTop (𝓝 β))
    (hc : 0 < C) (bounds : ∀ᶠ i in atTop, N i = M i * B i ∧
      (ordinaryRank F (N i):ℝ) ≤ C * W i * ordinaryRank F (B i) ∧ W i ≤ ordinaryRank F (M i)) :
    Tendsto (fun i => Real.log (W i) / Real.log (N i)) atTop (𝓝 ((1-β)*exponent F)) := by
  have hb := grow_of_ratio N B hn pos ratio
  have hm : Tendsto M atTop atTop := by
    apply grow_of_ratio N M hn (sub_pos.mpr lt)
    refine ((tendsto_const_nhds (x:=(1:ℝ))).sub ratio).congr' ?_
    filter_upwards [bounds,hn.eventually (eventually_ge_atTop 2)] with i h ni
    have e := h.1
    have p : 0 < M i * B i := by omega
    have mp : 0 < M i := Nat.pos_of_ne_zero (fun e => by simp [e] at p)
    have bp : 0 < B i := Nat.pos_of_ne_zero (fun e => by simp [e] at p)
    have n : (1:ℝ) < N i := by exact_mod_cast (show 1 < N i from ni)
    have pn := Real.log_pos n
    have he : Real.log (N i) = Real.log (M i) + Real.log (B i) := by
      rw [e,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    apply (eq_div_iff pn.ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ pn.ne']
    linarith
  exact worker_limit F N B M W hn hb hm ratio hc bounds
end
end Agreement
