import FragWeak
import FragThinCost

/-! Simultaneous weak matching and adaptive thinning. A marked-set
budget of 2 u m^(δ/2) log c suffices for density c. The allowed
alphabet exponent is positive and the error target can be arbitrarily
small, uniformly in c. -/
noncomputable section
namespace Frag
open Comparison Comparison.Depth Filter
open Real (log exp)
variable {d δ ω ξ τ ε m : ℝ} {u : ℕ}

lemma ratio_power (hm : 1 < m) (b : ℝ) (hb : 0 < b) (hb' : b ≤ m^τ)
    (ht : (ξ+τ)*u ≤ δ/2) : m^(-(δ/2)) ≤ (m^(-ξ)/b)^u := by
  have hp : 0 < m := by linarith
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hp (-ξ)).le hb hb') u)
  rw [← Real.rpow_sub hp,← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_le hm.le (by linarith)

theorem thin_general (hu : 0 < u) (_hω : 0 < ω) (hδ : 0 < δ) (hδ' : δ < ω/2)
    (hξ : 0 < ξ) (ht : (ξ+τ)*u ≤ δ/2) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, ∀ (B : Type) [Fintype B] [Nonempty B],
      Fintype.card B ≤ m^(ω/2) → Fintype.card B ≤ m^τ →
        ∀ (L : ℕ) (c : ℝ), 0 < c → 2*u*log c ≤ m^(-(δ/2))*L →
          ThinCost B u ⌈m^δ⌉₊ L (m^(-ξ)) c (m^(-ω)) ε (weakRate m δ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Sparse.absorb_power (show -ω + ω/2 < -δ by linarith) (u:ℝ),
    Sparse.absorb_power (show -δ < -(δ/2) by linarith) (2*(7+2*|log ε|))] with
    m hm hp he
  intro B _ _ hb hb' L c hc hscale
  have hp' : 0 < m := by linarith
  have hr := ratio_power hm _ (by positivity) hb' ht
  refine Slow.thin_cost hp' (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos hm.le (by linarith))
    (Real.rpow_le_one_of_one_le_of_nonpos hm.le (by linarith))
    (by positivity) hc hε hu ?_ ?_ (hscale.trans (mul_le_mul_of_nonneg_right hr (by positivity)))
  · rw [Real.rpow_add hp'] at hp
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ m^(-ω))) (by positivity)).trans hp
  · linarith

theorem thin_uniform (hd : 0 < d) (hω : 0 < ω) : ThinUniform d ω := by
  obtain ⟨u,δ₀,hu,hδ₀,hw⟩ := weak_uniform hd hω
  let δ := min (δ₀/2) (ω/4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ' : δ < ω/2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδ₁ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let ξ₀ := δ/(4*u)
  have hu' : 0 < (u:ℝ) := by positivity
  have hξ₀ : 0 < ξ₀ := by unfold ξ₀; positivity
  refine ⟨ξ₀,hξ₀,?_⟩
  intro ξ hξ hξ'
  let τ := min ξ₀ (ω/2)
  have ht : (ξ+τ)*u ≤ δ/2 := by
    have hh := mul_le_mul_of_nonneg_right
      (add_le_add hξ'.le (min_le_left ξ₀ (ω/2))) hu'.le
    have hh' : ξ₀*(4*u) = δ := div_mul_cancel₀ _ (by positivity)
    unfold τ
    linarith
  refine ⟨τ,lt_min hξ₀ (by positivity),?_⟩
  intro ε hε
  filter_upwards [eventually_gt_atTop (1:ℝ),hw δ hδ hδ₁ ε hε,
    thin_general hu hω hδ hδ' hξ ht hε,
    Sparse.absorb_power (show -ω < -(δ/2) by linarith) (2*(u:ℝ))] with
    m hm hw' hthin hc'
  intro V B _ _ _ _ _ hv _ hb p hp hp' L _ c hc hscale
  have hb' := hb.trans (Real.rpow_le_rpow_of_exponent_le hm.le
    (show τ ≤ ω/2 from min_le_right _ _))
  refine ⟨u,⌈m^δ⌉₊,weakRate m δ,hw' V B hv hb' p hp hp',hthin B hb' hb L c hc ?_⟩
  linarith [mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 2*(u:ℝ)),
    mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg L)]

end Frag
