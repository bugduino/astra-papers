import SparseEventually
/-! A uniform quantitative iteration step. The slack exponent can be
chosen arbitrarily small before the thinning experiment is constructed. -/
noncomputable section
namespace Sparse
open Filter
open Real (log exp)
variable {u : ℕ} {σ a L d β γ η D : ℝ}

theorem absorb_power {x y : ℝ} (h : x < y) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, C * N^x ≤ N^y := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (0:ℝ)] with N hN hn
  change C ≤ N^(y-x) at hN
  rwa [Real.rpow_sub hn,le_div_iff₀ (Real.rpow_pos_of_pos hn _)] at hN

def budgetStep (p S H η D N : ℝ) (u : ℕ) :=
  N^η * (max p (S^u) * (H/p) + N^(-D))

theorem step_algebra {p S H C F E N : ℝ} (hp : 0 < p) (_hS : 0 < S)
    (hh : 0 ≤ H) (hC : 0 ≤ C) (_hF : 0 ≤ F) (hN : 0 < N) (hf : F ≤ C)
    (h : 36*C ≤ N^η) (he : E ≤ F * (H+N^(-D))) (u : ℕ) :
    2*(2*(E + (S^u*C)*(8*H/p))) ≤ budgetStep p S H η D N u := by
  let X := max p (S^u)*(H/p)
  have hn := div_nonneg hh hp.le
  have h1 : H ≤ X := by
    have hh' := mul_le_mul_of_nonneg_right (le_max_left p (S^u)) hn
    rwa [mul_div_cancel₀ _ hp.ne'] at hh'
  have h2 : S^u*(H/p) ≤ X := mul_le_mul_of_nonneg_right (le_max_right _ _) hn
  have hm := hh.trans h1
  have h3 := he.trans (mul_le_mul hf
    (add_le_add h1 (le_refl (N^(-D)))) (by positivity) hC)
  unfold budgetStep
  change _ ≤ N^η * (X + _)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ X+N^(-D)))
  have h4 : S^u*C*(8*H/p) ≤ 8*C*X :=
    le_trans (le_of_eq (by ring : S^u*C*(8*H/p) = 8*C*(S^u*(H/p))))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  linarith [mul_nonneg hC (Real.rpow_pos_of_pos hN (-D)).le]

theorem finite_step {V : Type*} [Fintype V] [LinearOrder V] {μ : Law (Finset V)}
    {p q N S R l : ℝ} {r : ℕ} (ht : Tune d σ a L) (h : Scale u N R S l σ)
    (hN : Fintype.card V ≤ N)
    (hc : Compare a L σ R⁻¹ r u (gapSize u R))
    (hf : factor u (gapSize u R) R⁻¹ a ≤ R^(slack u))
    (hpen : Tilt.penaltyCost V r d L a r u ≤ N^(-D)) (hsl : 36*R^(slack u) ≤ N^η)
    (hd : Avoids μ d u) (A : Tilt p μ) (B : Tilt q μ)
    (he : q = σ/8*(p*l)) (hq : q ≤ 1/2) :
    Nonempty (Coupling μ q (q*budgetStep p S A.cost η D N u)) ∧
      B.cost/q ≤ budgetStep p S A.cost η D N u := by
  let E := 2 * (A.count R⁻¹ l σ (S^u*R^(slack u)) + S^u*R^(slack u)*(8*A.cost/p))
  have hs := one_step A h.rates he B.hp hq B
  have hpos := factor_pos hc h.rates.θpos
  have hH := (A.count_bound h.rates h.core_rates hN hc hd ht.hd).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hpen) hpos.le)
  have he' : 2*E ≤ budgetStep p S A.cost η D N u :=
    step_algebra A.hp h.hs A.cost_nn (pow_nonneg h.pos.le _) hpos.le
      (zero_lt_one.trans_le h.n) hf hsl hH u
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hh : B.cost ≤ 2*(q*E) := by
    have h1 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact (le_div_iff₀ hlog).mpr (mul_le_of_le_one_right B.cost_nn h1) |>.trans hs.2
  have hh' : B.cost/q ≤ 2*E := (div_le_iff₀ B.hp).mpr (by linarith)
  have hE := (div_nonneg B.cost_nn B.hp.le).trans hh'
  exact ⟨Coupling.weaken hs.1 (mul_le_mul_of_nonneg_left (by linarith : E ≤ _) B.hp.le),
    hh'.trans he'⟩

theorem uniform_step (hu : 0 < u) (hd : 0 ≤ d) (hd' : d < 1)
    (hβ : 0 < β) (hη : 0 < η) (D : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ (V : Type*) [Fintype V] [LinearOrder V],
      Fintype.card V ≤ N → ∀ {μ : Law (Finset V)}, Avoids μ d u →
      ∀ {p q : ℝ} (A : Tilt p μ) (B : Tilt q μ), q ≤ 1/2 → q ≤ 2*p*N^(-β) →
      Nonempty (Coupling μ q (q*budgetStep p (N^(-β)) A.cost η D N u)) ∧
      B.cost/q ≤ budgetStep p (N^(-β)) A.cost η D N u := by
  obtain ⟨σ,a,L,ht⟩ := tune_exists hd hd'
  obtain ⟨γ,hγ,hg,hg',hg''⟩ := choose_gamma u hβ hη
  filter_upwards [scales_exist hu ht hγ hg hg' (32/σ),
    observations_exist ht hγ D u,absorb_power hg'' 36,
    (tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop (8*(u:ℝ)^2*(u+1)/a)),
    (tendsto_rpow_atTop hγ).eventually (eventually_ge_atTop (4*(u:ℝ)*(u+1)*2^u/a)),
    eventually_ge_atTop (1+((u:ℝ)+1)*2^u),eventually_gt_atTop (0:ℝ)] with
    N hsc ho hsl h1 h2 hN hn
  intro V _ _ hV μ hh p q A B hq hq'
  have hs := ht.hσ
  have hp := A.hp
  have hq0 := B.hp
  let l := q/(σ/8*p)
  have hl : 0 < l := by unfold l; positivity
  have he : q = σ/8*(p*l) := by unfold l; field_simp; ring
  have hls : 2*l ≤ 32/σ * N^(-β) := by
    unfold l
    rw [← mul_div_assoc,div_mul_eq_mul_div 32 σ,div_le_div_iff₀ (by positivity) hs]
    linarith [mul_le_mul_of_nonneg_right hq' hs.le]
  have h := hsc l hl hls
  obtain ⟨r,hr,hr',hp1,hp2⟩ := ho
  have hu' : 8*(u:ℝ)^2*(u+1) ≤ a*N^γ := by
    rw [mul_comm a]; exact (div_le_iff₀ ht.ha).mp h1
  have hu'' : 4*(u:ℝ)*(u+1)*2^u ≤ a*N^γ := by
    rw [mul_comm a]; exact (div_le_iff₀ ht.ha).mp h2
  rw [Real.rpow_mul_natCast hn.le] at hsl
  exact finite_step ht h hV (scale_compare h ht hr hr' hu') (scale_factor h ht hu'')
    (penalty_bound V hu hV hN D hp1 hp2) hsl hh A B he hq

end Sparse
