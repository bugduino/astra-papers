import FragTune

/-! Uniformity under a polynomially small gap from complete avoidance.
The exponent ρ is fixed before the word law or the size scale. -/
noncomputable section
namespace Frag.Slow
open Sparse Filter
open Real (log exp)
variable {ρ β γ D η s ε : ℝ} {u : ℕ}

theorem moving_step (hu : 0 < u) (hβ : 0 < β) (hη : 0 < η) (D : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ N : ℝ in atTop, ∀ (V : Type*) [Fintype V] [LinearOrder V],
      Fintype.card V ≤ N → ∀ {μ : Law (Finset V)}, Avoids μ (d (N^ρ)) u →
      ∀ {p q : ℝ} (A : Tilt p μ) (B : Tilt q μ), q ≤ 1/2 → q ≤ 2*p*N^(-β) →
      Nonempty (Coupling μ q (q*budgetStep p (N^(-β)) A.cost η D N u)) ∧
      B.cost/q ≤ budgetStep p (N^(-β)) A.cost η D N u := by
  obtain ⟨γ,hγ,hg,hg',hg''⟩ := choose_gamma u hβ hη
  let ρ := γ/5
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ < γ := by unfold ρ; linarith
  have hρ'' : ρ*(4:ℕ) < γ := by unfold ρ; norm_num; linarith
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [scales hu hγ hg hg',absorb_power hg'' 36,
    absorb_power hρ'' (1024*(3*u+1:ℝ)),log_affine hρ (4*(D+u+1)) 0,
    absorb_power hρ' (4*(8*(u:ℝ)^2*(u+1))),
    absorb_power hρ' (4*(4*(u:ℝ)*(u+1)*2^u)),
    eventually_ge_atTop (1+((u:ℝ)+1)*2^u),eventually_gt_atTop (1:ℝ)] with
    N hsc hsl hb hc h1 h2 hN hn
  have hn' : 0 < N := by linarith
  have hy : 1 ≤ N^ρ := Real.one_le_rpow hn.le hρ.le
  have hy' := Real.rpow_pos_of_pos hn' ρ
  have ht := tune hy
  intro V _ _ hV μ hh p q A B hq hq'
  have hs := ht.hσ
  have hp := A.hp
  have hq0 := B.hp
  let l := q/(σ (N^ρ)/8*p)
  have hl : 0 < l := by unfold l; positivity
  have he : q = σ (N^ρ)/8*(p*l) := by unfold l; field_simp; ring
  have hls : 2*l ≤ 32/(σ (N^ρ)) * N^(-β) := by
    unfold l
    rw [← mul_div_assoc,div_mul_eq_mul_div 32 _,div_le_div_iff₀ (by positivity) hs]
    linarith [mul_le_mul_of_nonneg_right hq' hs.le]
  rw [Real.rpow_mul_natCast hn'.le] at hb
  have h := hsc hy hls hl hb
  have hr' : 4*(N^ρ)^2 < N^γ := by
    have hh := pow_le_pow_right₀ hy (show 2 ≤ 4 by decide)
    linarith [show 0 ≤ (u:ℝ)*(N^ρ)^4 by positivity,one_le_pow₀ (n := 2) hy]
  obtain ⟨hr,hr',hp1,hp2⟩ := observations hy hr' hn'
    (by simpa using hc.le : 4*(D+u+1)*log N ≤ N^ρ)
  have hu' : 8*(u:ℝ)^2*(u+1) ≤ a (N^ρ)*N^γ := by
    rw [a,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith
  have hu'' : 4*(u:ℝ)*(u+1)*2^u ≤ a (N^ρ)*N^γ := by
    rw [a,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    linarith
  rw [Real.rpow_mul_natCast hn'.le] at hsl
  exact finite_step ht h hV (scale_compare h ht hr hr' hu') (scale_factor h ht hu'')
    (penalty_bound V hu hV hN D hp1 hp2) hsl hh A B he hq

theorem moving_upper (hu : 0 < u) (hs : 0 < s) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ N : ℝ in atTop, ∀ (V : Type*) [Fintype V] [DecidableEq V],
      Fintype.card V ≤ N → ∀ {μ : Law (Finset V)}, Avoids μ (d (N^ρ)) u →
      Nonempty (Coupling μ (N^(-s)) (N^(1-s*(u+1:ℝ)+ε))) := by
  obtain ⟨k,β,η,hk,hβ,hη,hbk,hfin⟩ := steps_exist hu hs hε
  obtain ⟨ρ,hρ,hstep⟩ := moving_step hu hβ hη (k*β*u)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hstep,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (2:ℝ)),
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (2:ℝ))] with N h hn hl hl'
  intro V inst dec
  let ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have heq : dec = @LinearOrder.toDecidableEq V ord := Subsingleton.elim _ _
  subst dec
  intro hV μ hh
  have hn' : 0 < N := by linarith
  have hsmall : N^(-β) ≤ 1/2 := by
    rw [Real.rpow_neg hn'.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hl'
  have he : rateAt (N^(-β)) k = N^(-s) := by
    rw [rateAt,if_neg hk.ne',← Real.rpow_mul_natCast hn'.le,neg_mul,hbk]
  have hr := rateAt_bounds (Real.rpow_pos_of_pos hn' (-β)) hsmall k
  obtain ⟨B⟩ := tilt_exists μ hr.1 (hr.2.trans_lt half_lt)
  have hstep := Sparse.iterate hu hV hn hβ hη hl hsmall (h V hV hh) k le_rfl B
  have hsc : rateAt (N^(-β)) k * N^(exponent u β η k) = N^(-s+exponent u β η k) := by
    rw [he,Real.rpow_add hn']
  have hc := (hstep.2 hk)
  rw [hsc,he] at hc
  exact Coupling.weaken hc (Real.rpow_le_rpow_of_exponent_le hn.le hfin.le)

end Frag.Slow
