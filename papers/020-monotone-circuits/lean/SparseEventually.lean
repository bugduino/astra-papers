import SparseTune

/-! Eventual bounds with all choices of independent constants before N,
the source, the current rate, and the step-specific thinning rate. -/
noncomputable section
namespace Sparse
open Filter
open Real (log exp)
variable {u : ℕ} {σ a L d β γ η D : ℝ}

theorem log_affine (hγ : 0 < γ) (c b : ℝ) :
    ∀ᶠ N : ℝ in atTop, c*log N + b < N^γ := by
  have hh : 0 < 1 / (2*(|c|+1)) := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop hγ).bound hh,
    (tendsto_rpow_atTop hγ).eventually (eventually_gt_atTop (2*b)),
    eventually_gt_atTop (1:ℝ)] with N h h' hn
  have hn' : 0 < N := by linarith
  have hp := Real.log_pos hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos (Real.rpow_pos_of_pos hn' _),
    one_div,mul_comm _ (N^γ),← div_eq_mul_inv,le_div_iff₀ (by positivity : 0 < 2*(|c|+1))] at h
  change 2*b < N^γ at h'
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) hp.le]

theorem level_eventual (hγ : 0 < γ) (β : ℝ) (u : ℕ) :
    ∀ᶠ N : ℝ in atTop, levelC (((N^(-β))^u * (N^γ)^(slack u))⁻¹ * (2*N)^u) ≤ N^γ := by
  filter_upwards [log_affine hγ (128*(u*β-slack u*γ+u)) (128*(1+u*log 2)),
    eventually_gt_atTop (0:ℝ)] with N h hn
  have hβ := Real.rpow_pos_of_pos hn (-β)
  have hγ' := Real.rpow_pos_of_pos hn γ
  unfold levelC
  rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul (by norm_num) hn.ne',
    Real.log_rpow hn,Real.log_rpow hn]
  linarith

theorem scales_exist (hu : 0 < u) (ht : Tune d σ a L) (hγ : 0 < γ)
    (hg : γ * slack u ≤ 1) (hg' : γ * slack u ≤ β) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ l, 0 < l → 2*l ≤ C*N^(-β) →
      Scale u N (N^γ) (N^(-β)) l σ := by
  filter_upwards [level_eventual hγ β u,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hγ).eventually (eventually_gt_atTop 4),
    (tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop C),
    (tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop ((3*u+1)/σ^2))] with
    N hlevel hn hr hC herr
  intro l hl hls
  have hpos : 0 < N := by linarith
  have hs := ht.hσ
  refine ⟨hu,hr,?_,Real.rpow_pos_of_pos hpos _,?_,hl,?_,ht.hσ,ht.hσ',hlevel,?_⟩
  · rw [← Real.rpow_mul_natCast hpos.le]
    have he : γ*(deg u:ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left
      (show (deg u:ℝ) ≤ slack u by exact_mod_cast deg_le_slack hu) hγ.le).trans hg
    simpa using Real.rpow_le_rpow_of_exponent_le hn.le he
  · rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_add hpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn.le (by linarith)
  · exact hls.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_pos_of_pos hpos _).le)
  · rw [mul_comm (σ^2)]
    exact (div_le_iff₀ (by positivity : 0 < σ^2)).mp herr

theorem observations_exist (ht : Tune d σ a L) (hγ : 0 < γ) (D : ℝ) (u : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∃ r : ℕ, 0 < r ∧ 2*(r:ℝ) < N^γ ∧
      exp (-(r:ℝ)) ≤ N^(-(D+u+1)) ∧ (exp a * (d+exp (-L)))^r ≤ N^(-(D+u+1)) := by
  let c := exp a * (d+exp (-L))
  have hc : 0 < c := mul_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos ht.hd (Real.exp_pos _))
  have hlog : 0 < -log c := neg_pos.mpr (Real.log_neg hc ht.decay)
  let E := D+u+1
  let H := max 1 (max E (E/(-log c)))
  have hh : 1 ≤ H := le_max_left _ _
  have hh' : E ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have h'' : E ≤ H*(-log c) := (div_le_iff₀ hlog).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  filter_upwards [log_affine hγ (2*H) 2,eventually_gt_atTop (1:ℝ)] with N hN hn
  have hn' : 0 < N := by linarith
  have hpos := Real.log_pos hn
  have he : 0 < H*log N := mul_pos (by linarith) hpos
  let r := ⌈H*log N⌉₊
  have hrl : H*log N ≤ r := Nat.le_ceil _
  have hru : (r:ℝ) < H*log N+1 := Nat.ceil_lt_add_one he.le
  refine ⟨r,Nat.ceil_pos.mpr he,by linarith,?_,?_⟩
  · rw [← Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos hn' _),Real.log_exp,
       Real.log_rpow hn']
    change -(r:ℝ) ≤ -E*log N
    linarith [mul_le_mul_of_nonneg_right hh' hpos.le]
  · change c^r ≤ N^(-E)
    rw [← Real.log_le_log_iff (pow_pos hc _) (Real.rpow_pos_of_pos hn' _),
        Real.log_pow,Real.log_rpow hn']
    linarith [mul_le_mul_of_nonneg_right h'' hpos.le,mul_le_mul_of_nonneg_right hrl hlog.le]

theorem choose_gamma (u : ℕ) (hβ : 0 < β) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ γ * slack u ≤ 1 ∧ γ * slack u ≤ β ∧ γ * slack u < η := by
  have hs : (0:ℝ) < slack u := by unfold slack; positivity
  let e := min 1 (min β (η/2))
  refine ⟨e/(slack u), div_pos (lt_min zero_lt_one (lt_min hβ (by linarith))) hs,?_⟩
  rw [div_mul_cancel₀ _ hs.ne']
  exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)⟩

end Sparse
