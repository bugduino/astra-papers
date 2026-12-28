import SparseIteration

/-! Upper half of Theorem 4.1. Every epsilon and all fixed parameters
precede the eventual threshold. A coupling is an actual nonnegative
matrix on the original words and product samples. -/
noncomputable section
namespace Sparse
open Filter Finset
open Real (log)
variable {u : ℕ} {d s ε : ℝ}

theorem steps_exist (hu : 0 < u) (hs : 0 < s) (hε : 0 < ε) :
    ∃ (k : ℕ) (β η : ℝ), 0 < k ∧ 0 < β ∧ 0 < η ∧ β*k = s ∧
      -s + exponent u β η k < 1 - s*(u+1:ℝ) + ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (u:ℝ) (2*s*u^2/ε))
  have hk' : u < k := by exact_mod_cast ((le_max_left _ _).trans_lt hk)
  have hk0 : 0 < k := hu.trans hk'
  have hkR : (0:ℝ) < k := by positivity
  let β := s/k
  let η := ε/(2*(2*k+1))
  have hb : 0 < β := div_pos hs hkR
  have he : 0 < η := by unfold η; positivity
  have hh : β*k = s := div_mul_cancel₀ _ hkR.ne'
  refine ⟨k,β,η,hk0,hb,he,hh,?_⟩
  have hl := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hk)
  have he' : (2*(k:ℝ)+1)*η = ε/2 := by unfold η; field_simp; ring
  have hsmall : β*u^2 < ε/2 := by
    apply lt_of_mul_lt_mul_right _ hkR.le
    linarith [congrArg (fun x => x*(u:ℝ)^2) hh]
  rw [exponent,Nat.cast_sub hk'.le,he']
  linarith [congrArg (fun x => x*(u:ℝ)) hh]

def Upper {V : Type*} [Fintype V] [DecidableEq V] (μ : Law (Finset V)) (q E : ℝ) :=
  Nonempty (Coupling μ q E) ∧ ∃ M, Plan μ M ∧ kl (col M) (Frag.ber q) / log 2 ≤ E

theorem upper_ordered (hu : 0 < u) (hd : 0 ≤ d) (hd' : d < 1)
    (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ (V : Type*) [Fintype V] [LinearOrder V],
      Fintype.card V ≤ N → ∀ {μ : Law (Finset V)}, Avoids μ d u →
      Upper μ (N^(-s)) (N^(1-s*(u+1:ℝ)+ε)) := by
  obtain ⟨k,β,η,hk,hβ,hη,hbk,hfin⟩ := steps_exist hu hs hε
  filter_upwards [uniform_step hu hd hd' hβ hη (k*β*u),eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (2:ℝ)),
    (tendsto_rpow_atTop hβ).eventually (eventually_ge_atTop (2:ℝ)),
    absorb_power hfin ((log 2)⁻¹)] with N h hn hl hl' hδ
  intro V _ _ hV μ hh
  have hn' : 0 < N := by linarith
  have hsmall : N^(-β) ≤ 1/2 := by
    rw [Real.rpow_neg hn'.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hl'
  have he : rateAt (N^(-β)) k = N^(-s) := by
    rw [rateAt,if_neg hk.ne',← Real.rpow_mul_natCast hn'.le,neg_mul,hbk]
  have hr := rateAt_bounds (Real.rpow_pos_of_pos hn' (-β)) hsmall k
  obtain ⟨B⟩ := tilt_exists μ hr.1 (hr.2.trans_lt half_lt)
  have hstep := iterate hu hV hn hβ hη hl hsmall (h V hV hh) k le_rfl B
  have hsc : rateAt (N^(-β)) k * N^(exponent u β η k) = N^(-s+exponent u β η k) := by
    rw [he,Real.rpow_add hn']
  constructor
  · have hc := (hstep.2 hk)
    rw [hsc,he] at hc
    exact Coupling.weaken hc (Real.rpow_le_rpow_of_exponent_le hn.le hfin.le)
  · refine ⟨B.mat,B.plan,?_⟩
    rw [← he]
    change B.cost / log 2 ≤ _
    have hb := (div_le_iff₀ B.hp).mp hstep.1
    rw [mul_comm,hsc] at hb
    rw [div_eq_mul_inv,mul_comm]
    exact (mul_le_mul_of_nonneg_left hb
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))).trans hδ

theorem upper (hu : 0 < u) (hd : 0 ≤ d) (hd' : d < 1)
    (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ (V : Type*) [Fintype V] [DecidableEq V],
      Fintype.card V ≤ N → ∀ {μ : Law (Finset V)}, Avoids μ d u →
      Upper μ (N^(-s)) (N^(1-s*(u+1:ℝ)+ε)) := by
  filter_upwards [upper_ordered hu hd hd' hs hε] with N h
  intro V inst dec
  let ord := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have heq : dec = @LinearOrder.toDecidableEq V ord := Subsingleton.elim _ _
  subst dec
  exact @h V inst ord

theorem sharp_upper {w : ℕ} {z : ℝ} (hz : 1/2 < z) (h1 : z < 1)
    (hw : 0 < w) (hgeo : 1 ≤ geo z w) (hmin : ∀ j < w, geo z j < 1)
    (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (V : Type*) [Fintype V] [DecidableEq V],
      Fintype.card V = N → ∀ μ : Law (Finset V), LocalCap μ id z →
      Upper μ ((N:ℝ)^(-s)) ((N:ℝ)^(1-s*w+ε)) := by
  have hn : 0 < z := by linarith
  have hw' : 1 < w := by
    by_contra! h
    have hh : geo z 1 = z := by simp [geo]
    linarith [geo_mono hn.le h]
  have hu : 0 < w-1 := by omega
  have hd : 0 ≤ geo z (w-1) := sum_nonneg fun _ _ => pow_nonneg hn.le _
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (upper hu hd (hmin _ (by omega)) hs hε)
  filter_upwards [h] with N hN
  intro V _ _ he μ hc
  have h' := hN V (show (Fintype.card V : ℝ) ≤ N by simp [he]) (μ:=μ)
    (avoidmatch μ id hn.le hc (w-1))
  rwa [Nat.cast_sub hw, Nat.cast_one,sub_add_cancel] at h'

end Sparse
