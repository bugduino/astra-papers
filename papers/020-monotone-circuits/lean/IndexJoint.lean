import IndexTransport

/-! The two lower bounds with the same loss and alphabet exponent. -/
noncomputable section
namespace Comparison.Lifting
open Depth Frag Real Filter
open scoped Classical
variable {x a ξ ν τ D ε : ℝ} {m n b : ℕ}

theorem init_g (hx : 32 ≤ x) {z : ℝ} (hz : x⁻¹ ≤ z) (b : ℕ) :
    (b:ℝ)/exp z ≤ b*(1-(x^6)⁻¹) := by
  have hp : 0 < x := by linarith
  have h : 1 + x⁻¹ ≤ exp z := by linarith [add_one_le_exp z]
  have hi : (x^6)⁻¹ ≤ 1/(x+1) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (by have hh := xp hx (show 1 < 6 by decide); rw [pow_one] at hh; linarith)
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (inv_anti₀ (by positivity) h).trans
  rw [show (1+x⁻¹)⁻¹ = 1-1/(x+1) by field_simp]
  linarith

theorem joint_finite [NeZero m] (hD : 1 ≤ D)
    (hm : 1 < (m:ℝ)) (hl : 1 ≤ log m) (ha : 0 < a) (ha' : a < 1/8) (he : 8*a ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ < a/192) (hν : ν < a/192)
    (hτ : τ < ξ) (hx : x = (m:ℝ)^(a/192)) (hc : 64/a ≤ x)
    (hc' : 2/(a^2/(100*D)) ≤ x)
    (hs : Space (n*m) x (1/16)) (hn : 1 ≤ n) (hn' : (↑(n*m):ℝ) ≤ (m:ℝ)^D)
    (hb : 2 ≤ b) (hb' : (b:ℝ) ≤ (m:ℝ)^τ)
    (hp : ∀ (B : Type) [Fintype B] [Nonempty B], Fintype.card B = b →
      PostTest (n*m) ((m:ℝ)^(-ξ)) (b/exp ((m:ℝ)^(-ν))) (Fin n) (Fin m) B)
    (htr : ∀ (B : Type) [Fintype B] [Nonempty B], Fintype.card B = b →
      let G := (b:ℝ)/exp ((m:ℝ)^(-ν))
      let r := (m:ℝ)^(-ξ)
      Restore (Fin n) (Fin m) B ((m:ℝ)^(2*a)) ((m:ℝ)^a) G r
        ((1-3*a)*log m) (x^24)⁻¹ (debit x) ∧
      ∀ w : ℕ, 0 < w → w ≤ n →
        Switch (Fin n) (Fin m) B ((m:ℝ)^(2*a)) ((m:ℝ)^a)
          (b/(1+(x^6)⁻¹)) G r (colWidth w x) (switchWidth w x) (fixedWidth w x)) :
    IndexAt n m b (1-ε) ∧ DepthAt n m b (1-ε) := by
  have hD' : 0 < D := by linarith
  have hx1 := hs.hx
  have hx0 : 0 < x := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hb0 : 0 < b := by omega
  have hmn : m ≤ n*m := Nat.le_mul_of_pos_left _ hn
  have hbm : (b:ℝ) ≤ m :=
    hb'.trans ((rpow_le_rpow_of_exponent_le hm.le (by linarith : τ ≤ 1)).trans (rpow_one _).le)
  have hr : x⁻¹ ≤ (m:ℝ)^(-ξ) := by
    rw [hx,← rpow_neg hm0.le]
    exact rpow_le_rpow_of_exponent_le hm.le (by linarith)
  have hr' : (m:ℝ)^(-ξ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hm.le (by linarith)
  have hg := init_g hx1 (z:=(m:ℝ)^(-ν)) (by
    rw [hx,← rpow_neg hm0.le]
    exact rpow_le_rpow_of_exponent_le hm.le (by linarith)) b
  constructor
  · exact index_at hm ha ha' he hD hn' hmn le_rfl
      (le_trans (by exact_mod_cast hbm : b ≤ m) hmn) hb hx hx1 hs.hr
      ((div_le_iff₀ (by positivity)).mp hc')
      (by rw [← one_div]; exact (div_le_div_of_nonneg_right (by norm_num) ha.le).trans hc)
      ((inv_anti₀ hx0 (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ x) (show 1 ≤ 24 by decide))).trans hr) hr' (by positivity) hg
      (by positivity) le_rfl hp (fun B _ _ hB => (htr B hB).2)
  · exact depth_at hm ha he le_rfl (by positivity)
      (hg.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))))
      (rates hs hm hl ha ha' hx hc hr hr') hp (fun B _ _ hB => (htr B hB).1) ha'

def JointIndex :=
  ∀ (D ε : ℝ), 1 ≤ D → 0 < ε → ∃ τ : ℝ, 0 < τ ∧
    ∀ᶠ m : ℕ in atTop, ∀ n b : ℕ, 1 ≤ n → (n:ℝ) ≤ (m:ℝ)^D →
      2 ≤ b → (b:ℝ) ≤ (m:ℝ)^τ →
        IndexAt n m b (1-ε) ∧ ∀ [NeZero m], DepthAt n m b (1-ε)

theorem joint_from_frames (tr : FromFrames) : JointIndex := by
  intro D ε hD he
  let a := min (ε/8) (1/16)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1/8 := by unfold a; linarith [min_le_right (ε/8) ((1:ℝ)/16)]
  have he' : 8*a ≤ ε := by unfold a; linarith [min_le_left (ε/8) ((1:ℝ)/16)]
  have hd : 1 ≤ D+1 := by linarith
  obtain ⟨K,ξ,ν,τ,hK,hξ,hξ',hν,hν',hτ,hτ',hf⟩ := frames hd ha
  have htr := tr hd ha ha' hK hξ hξ' hν hν' hτ hτ' hf
  have hα : 0 < a/192 := by positivity
  have hg := tendsto_rpow_atTop hα
  have hu := space_uniform hd hα (by norm_num : (0:ℝ) < 1/16) le_rfl
  have hh := tendsto_natCast_atTop_atTop (R:=ℝ)
  refine ⟨τ,hτ,?_⟩
  filter_upwards [htr,hh.eventually hf,hh.eventually hu,
    hh.eventually (hg.eventually (eventually_ge_atTop (64/a))),
    hh.eventually (hg.eventually (eventually_ge_atTop (2/(a^2/(100*(D+1)))))),
    hh.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    eventually_gt_atTop 1] with m ht hf' hs hc hc' hl hm n b hn hn' hb hb'
  haveI : NeZero m := ⟨by omega⟩
  have hm0 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hN : (↑(n*m):ℝ) ≤ (m:ℝ)^(D+1) := by
    rw [Nat.cast_mul,rpow_add_one (by linarith : (m:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg _)
  have hmn : (m:ℝ) ≤ ↑(n*m) := by exact_mod_cast Nat.le_mul_of_pos_left m hn
  have h := joint_finite hd hm0 hl ha ha' he' hξ hξ' hν' hτ' rfl hc hc'
    (hs _ hmn hN) hn hN hb hb' (fun B _ _ hB => by
      letI : DecidableEq B := Classical.decEq B
      subst b
      exact (hf' (Fin n × Fin m) B _ (by simp) hmn hN hb hb').post)
    (ht n b hn hN hb hb')
  exact ⟨h.1,by intro hnt; exact h.2⟩

theorem JointIndex.width (h : JointIndex) : TriangleIndex := by
  intro D ε hD he
  obtain ⟨τ,hτ,hh⟩ := h D ε hD he
  refine ⟨_,hτ,?_⟩
  filter_upwards [hh] with m hm n b hn hn' hb hb'
  exact (hm n b hn hn' hb hb').1
end Comparison.Lifting
