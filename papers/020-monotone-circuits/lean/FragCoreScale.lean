import FragCoreFinite
import SparseIterationStep

/-! Scale calibration for the conditional mixture. The small rate can
be any fixed multiple of N^(-β). The large rate need only dominate an
appropriately chosen inverse power. -/
noncomputable section
namespace Frag.Mixture
open Sparse Finset Filter
open Real (log exp)
variable {V : Type} [Fintype V] [LinearOrder V]
  {p t N δ τ σ ε R l S β γ c d : ℝ} {u : ℕ}

lemma extend_scale (h : Scale u N R S l σ) (ht : 2 ≤ R*t) (ht' : t ≤ 1/2) :
    2*l < t ∧ CoreRates (2*l) t (remain t (2*l/t)) N (R^(deg u))⁻¹
      (S^u * R^(slack u)) σ R u := by
  have hc := h.core_rates
  have ht0 : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) ht) h.pos.le
  have ht1 : t < 1 := by linarith
  have hl : 2*l < t := lt_of_mul_lt_mul_left (by linarith [h.small]) h.pos.le
  have hr := remain_bounds ht0 ht1 (div_pos hc.hp ht0) ((div_lt_one ht0).mpr hl)
  refine ⟨hl,hc.hp,hc.hp1,ht0,ht1,hr.1,hr.2,?_,hc.hN,hc.hd,hc.hτ,hc.hτ1,hc.hsize,
    hc.hW,?_,hc.hwp,hc.hσ,hc.error⟩
  · rw [remain,mul_sub t,mul_one,mul_div_cancel₀ _ ht0.ne']
    have hh := sub_pos.mpr hc.hp1
    field_simp
    ring
  · rw [weight,← one_div,div_le_iff₀ (mul_pos ht0 (sub_pos.mpr ht1)),← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr ht1.le)]

lemma calibrate (hd : 0 < d) (hu : d < u) (hβ : 0 < β) (hc : 0 < c)
    (hε : 0 < ε) : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (V : Type) [Fintype V] [LinearOrder V], Fintype.card V ≤ N →
        ∀ t : ℝ, 2 ≤ N^γ*t → t ≤ 1/2 → c*N^(-β) < t ∧
          ∀ A : Finset (Finset V), (c*N^(-β))^d ≤ size (c*N^(-β)) A →
            Close (c*N^(-β)) t ε A u := by
  have hu' : 0 < u := by exact_mod_cast hd.trans hu
  let σ := min (1/8) (ε/2)
  have hσ : 0 < σ := lt_min (by norm_num) (by positivity)
  have hx : 0 < ε-σ := sub_pos.mpr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hs : Tune 0 σ (1/2) 1 := by
    refine ⟨le_rfl,by norm_num,zero_le_one,?_,hσ,min_le_left _ _,?_⟩
    · linarith [show σ ≤ 1/8 from min_le_left _ _]
    rw [zero_add,← Real.exp_add,Real.exp_lt_one_iff]
    norm_num
  obtain ⟨γ,hγ,hg,hg',hg''⟩ := choose_gamma u hβ (mul_pos hβ (sub_pos.mpr hu))
  have he : -β*u + γ*slack u < -β*d := by linarith
  have hc' : 0 < (ε-σ)*c^d := mul_pos hx (Real.rpow_pos_of_pos hc _)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [scales_exist hu' hs hγ hg hg' c,absorb_power he ((ε-σ)*c^d)⁻¹,
    eventually_gt_atTop (1:ℝ)] with N hsc he' hn
  have hn' : 0 < N := by linarith
  have h : Scale u N (N^γ) (N^(-β)) (c*N^(-β)/2) σ :=
    hsc _ (by positivity) (by linarith)
  intro V _ _ hV t ht ht'
  obtain ⟨hl,hr⟩ := extend_scale h ht ht'
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hl hr
  refine ⟨hl,?_⟩
  intro A hA
  have hp : 0 < (c*N^(-β))^d := Real.rpow_pos_of_pos (by positivity) _
  refine fixed_rates hr hV hl A (hp.trans_le hA) (le_trans ?_
    (mul_le_mul_of_nonneg_left hA hx.le))
  rw [Real.mul_rpow hc.le (by positivity),← Real.rpow_mul hn'.le,← mul_assoc]
  rw [Real.rpow_add hn',Real.rpow_mul_natCast hn'.le,Real.rpow_mul_natCast hn'.le,
    inv_mul_le_iff₀ hc'] at he'
  exact he'

end Frag.Mixture
