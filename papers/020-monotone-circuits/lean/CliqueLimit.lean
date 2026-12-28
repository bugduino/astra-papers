import CliqueLift
import DirectLoss

/-! Uniformity of the clique lower bound, including the transition
between bounded and growing numbers of colors. All logs here are natural. -/
noncomputable section
namespace Comparison
open Finset Filter Real Lists Direct

def TriangleIndex :=
  ∀ (D ε : ℝ), 1 ≤ D → 0 < ε → ∃ τ : ℝ, 0 < τ ∧
    ∀ᶠ m : ℕ in atTop, ∀ k b : ℕ, 1 ≤ k → (k:ℝ) ≤ (m:ℝ)^D →
      2 ≤ b → (b:ℝ) ≤ (m:ℝ)^τ → IndexAt k m b (1-ε)

variable {m k N d c : ℕ} {D τ δ ε : ℝ}

theorem alphabet_fits (hD : 1 ≤ D) (ht : 0 < τ) (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 < k → (k:ℝ) ≤ (m:ℝ)^D →
      ((↑(d+2+draws (2*d) k):ℝ)) ≤ (m:ℝ)^τ := by
  let C := ((d:ℝ)+2) + 2*d*(D/log 2 + 1)*(2*d+3)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hD' : 0 < D := by linarith
  have hp : 0 < C := by unfold C; positivity
  have ho := ((isLittleO_log_rpow_atTop ht).def (inv_pos.mpr hp))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with m hm hml hmp
  change 1 ≤ log (m:ℝ) at hml
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (m:ℝ)),
    Real.norm_of_nonneg (by positivity : 0 ≤ (m:ℝ)^τ),← div_eq_inv_mul,le_div_iff₀ hp] at hm
  intro k hk hk'
  have hki := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hk
  have hhi := log_le_log (by positivity : 0 < (2:ℝ)^(Nat.clog 2 k).pred)
    (le_trans (by exact_mod_cast hki.le : (2:ℝ)^(Nat.clog 2 k).pred ≤ k) hk')
  rw [log_pow,log_rpow (by positivity)] at hhi
  have hcl : (Nat.clog 2 k:ℝ) ≤ (D/log 2 + 1)*log m := by
    have hc : (Nat.clog 2 k:ℝ) ≤ (↑(Nat.clog 2 k).pred:ℝ)+1 := by
      exact_mod_cast (show Nat.clog 2 k ≤ (Nat.clog 2 k).pred+1 by rw [Nat.pred_eq_sub_one]; omega)
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact hc.trans (add_le_add ((le_div_iff₀ hl).mpr hhi) hml)
  apply le_trans _ hm
  unfold draws C
  push_cast
  calc
    _ ≤ ((d:ℝ)+2)*log m + 2*d * (((D/log 2 + 1)*log m)*(2*d+3)) := by
      exact add_le_add (le_mul_of_one_le_right (by positivity) hml)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcl (by positivity)) (by positivity))
    _ = _ := by ring

theorem floor_frame (hd : 0 < δ) (hk : 0 < k)
    (hN : 1 ≤ (N:ℝ)) (hl : (k:ℝ) ≤ (N:ℝ)^(1-δ))
    (h : 2 ≤ (N:ℝ)^(δ/2)) :
    1 ≤ N / k ∧ (N:ℝ)^(δ/2) ≤ (↑(N/k):ℝ) ∧ (k:ℝ) ≤ (↑(N/k):ℝ)^(2/δ) ∧
      δ * log N ≤ log ((N:ℝ)/k) ∧ (N:ℝ)/k ≤ 2*(↑(N/k):ℝ) := by
  have hp : 0 < (N:ℝ) := by linarith
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkn := hl.trans (show (N:ℝ)^(1-δ) ≤ N from
    (rpow_le_rpow_of_exponent_le hN (by linarith : 1-δ ≤ 1)).trans_eq (rpow_one _))
  have hm : 1 ≤ N/k := Nat.div_pos (by exact_mod_cast hkn) hk
  have hq : (N:ℝ)/k ≤ 2*(↑(N/k):ℝ) := by
    have hc : (N:ℝ) < (k:ℝ) * ((↑(N/k):ℝ)+1) := by
      exact_mod_cast Nat.lt_mul_div_succ N hk
    have hm' : (1:ℝ) ≤ (↑(N/k):ℝ) := by exact_mod_cast hm
    rw [div_le_iff₀ hk']
    nlinarith
  have hl' : (N:ℝ)^δ ≤ (N:ℝ)/k := by
    rw [le_div_iff₀ hk']
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by
      rw [← rpow_add hp,add_sub_cancel, rpow_one])
  have hs : (N:ℝ)^(δ/2) ≤ (↑(N/k):ℝ) := by
    have he := hl'.trans hq
    have hev : (N:ℝ)^δ = (N:ℝ)^(δ/2) * (N:ℝ)^(δ/2) := by
      rw [← rpow_add hp]; ring_nf
    rw [hev] at he
    nlinarith
  refine ⟨hm,hs,?_,?_,hq⟩
  · have hh := rpow_le_rpow (by positivity) hs (by positivity : 0 ≤ 2/δ)
    rw [← rpow_mul hp.le,show δ/2*(2/δ) = 1 by field_simp,rpow_one] at hh
    exact hkn.trans hh
  · simpa only [Real.log_rpow hp] using log_le_log (by positivity) hl'

theorem log_translate {s : ℕ} {u x : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hu : 1-ε/2 ≤ u) (hu' : u ≤ 1) (hm : 1 ≤ m)
    (hx : 0 < x) (hxm : x ≤ 2*m) (hl : 4*log 4 ≤ ε*log x)
    (hs : (m:ℝ)^(u*(c+1)) ≤ 3*s+1) :
    (1-ε) * (c+1) * log x ≤ log s := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hu0 : 0 < u := by linarith
  have h4 : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]; ring
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hl' : 0 < log x := pos_of_mul_pos_right (by linarith : 0 < ε*log x) he.le
  have hq := log_le_log hx hxm
  rw [log_mul (by norm_num) hp.ne'] at hq
  have hm1 : 1 < (m:ℝ) := (Real.log_pos_iff hp.le).mp (by nlinarith)
  have hs0 : 0 < s := by
    by_contra! h
    have hh := (Real.one_lt_rpow hm1 (by positivity : 0 < u*((c:ℝ)+1))).trans_le hs
    simp [Nat.eq_zero_of_le_zero h] at hh
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs0
  have hi := log_le_log (by positivity) (hs.trans (show 3*(s:ℝ)+1 ≤ 4*s by linarith))
  rw [log_rpow hp,log_mul (by norm_num) (by positivity)] at hi
  have loss : (1-ε)*log x + log 4 ≤ u*log m := by
    have hh := mul_le_mul_of_nonneg_left hq hu0.le
    have h' := mul_le_mul_of_nonneg_right hu hl'.le
    have ht := mul_le_mul_of_nonneg_right hu' h2.le
    have hslack : 2*(log 4+log 2) ≤ ε*log x := by linarith
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right loss (show 0 ≤ (c:ℝ)+1 by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

def Low (δ ε : ℝ) (N c : ℕ) (main : Bool) :=
  ∀ {V : Type} [Fintype V] [DecidableEq V], Fintype.card V = N →
    ∀ {s k : ℕ} (C : Circuit (V × V) s), c < k → (k:ℝ) ≤ (N:ℝ)^(1-δ) →
    (∀ (K : Finset V) (χ : V → Fin c), K.card = k →
      C.eval (color χ) < C.eval (clique K)) →
    (if main then log k else 0) + (1-ε) * (c+1) * log ((N:ℝ)/k) ≤ log s

theorem leading_log (th : TriangleIndex) (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ N in atTop, ∀ c, 2 ≤ c → Low δ ε N c false := by
  obtain ⟨d,h⟩ := exists_nat_gt (12 / ε)
  have hd0 : 4 ≤ d := by
    have hh := (div_lt_iff₀ he).mp h
    exact_mod_cast (show (4:ℝ) ≤ d by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  have hd1 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hD : 1 ≤ 2/δ := (le_div_iff₀ hd).mpr (by linarith)
  obtain ⟨τ,ht,hth⟩ := th _ (ε/4) hD (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hth.and (alphabet_fits hD ht d))
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (4*log 4/(ε*δ)))
  have htend : Tendsto (fun n : ℕ => (n:ℝ)^(δ/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually (eventually_ge_atTop (max 2 (M:ℝ))),hl,
    eventually_ge_atTop 1] with N hn hl' hN
  intro c hc V _ _ hV s k C hk hk' hC
  change 4*log 4/(ε*δ) ≤ log N at hl'
  obtain ⟨hm,hmp,hk'',hlog,hx⟩ := floor_frame hd (by omega : 0 < k)
    (by exact_mod_cast hN) hk' (le_trans (le_max_left _ _) hn)
  have hmM : M ≤ N/k := by exact_mod_cast ((le_max_right _ _).trans hn).trans hmp
  obtain ⟨ht1,ht2⟩ := hM _ hmM
  have he4 : 0 ≤ 1-ε/4 := by linarith
  have hf := clique_from_index hd0 hc hk hm (by rw [hV]; exact Nat.mul_div_le _ _)
    C hC he4 (fun b hb hb' => ht1 k b (by omega) hk'' hb
      (le_trans (by exact_mod_cast hb') (ht2 k (by omega) hk'')))
  have hu : 1-ε/2 ≤ (1-ε/4)*(1-3/d) := by
    have hh : 3/(d:ℝ) ≤ ε/4 := (div_le_iff₀ hd1).mpr (by nlinarith [(div_lt_iff₀ he).mp h])
    nlinarith [show 0 ≤ ε * (3/(d:ℝ)) by positivity]
  have hu' : (1-ε/4)*(1-3/(d:ℝ)) ≤ 1 :=
    (mul_le_of_le_one_right he4 (sub_le_self _ (by positivity))).trans (by linarith)
  have hi := (div_le_iff₀ (by positivity : 0 < ε*δ)).mp hl'
  simp only [Bool.false_eq_true,if_false,zero_add]
  have hkpos : 0 < k := by omega
  have hnpos : 0 < N := hN
  exact log_translate he he' hu hu' hm (by positivity) hx
    (hi.trans (by rw [show log N * (ε*δ) = ε * (δ * log N) by ring]
                  exact mul_le_mul_of_nonneg_left hlog he.le)) hf

theorem uniform_lower (th : TriangleIndex) (hd : 0 < δ) (hd' : δ < 1)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ N in atTop, ∀ c, 2 ≤ c → Low δ ε N c true := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2/(ε*δ))
  have he2 : 0 < ε/2 := by linarith
  have bounded : ∀ᶠ N in atTop, ∀ c ∈ range M, 2 ≤ c → Low δ ε N c true := by
    apply (eventually_all_finset _).mpr
    intro c _
    by_cases hc : 2 ≤ c
    · filter_upwards [Direct.fixed_asymptotic hc hd he,eventually_ge_atTop 1] with N h hN
      intro _ V _ _ hv s k C hk hk' hC
      have hh := h hv C hk hk' hC
      have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hkn := hk'.trans ((rpow_le_rpow_of_exponent_le hn
        (by linarith : 1-δ ≤ 1)).trans_eq (rpow_one _))
      have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hq := log_nonneg ((one_le_div hp).mpr hkn)
      simp only [if_true]
      exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (show (1-ε)*((c:ℝ)+1) ≤ (c:ℝ)+1-ε by nlinarith [Nat.cast_nonneg (α := ℝ) c]) hq) _) hh
    · exact Eventually.of_forall fun _ h => (hc h).elim
  filter_upwards [bounded,leading_log th hd hd' he2 (by linarith),
    eventually_ge_atTop 1] with N hb hl hN
  intro c hc V _ _ hv s k C hk hk' hC
  by_cases hm : c < M
  · exact hb c (mem_range.mpr hm) hc hv C hk hk' hC
  have hh := hl c hc hv C hk hk' hC
  simp only [if_true,Bool.false_eq_true,if_false,zero_add] at hh ⊢
  have hnp : (0:ℝ) < N := by exact_mod_cast hN
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkn := log_le_log hkp hk'
  rw [log_rpow hnp] at hkn
  have hn := log_natCast_nonneg N
  have h1 : δ * log N ≤ log ((N:ℝ)/k) := by
    rw [log_div hnp.ne' hkp.ne']
    linarith
  have h2 : 2 ≤ ((c:ℝ)+1) * (ε*δ) := by
    have hx : (M:ℝ) ≤ (c:ℝ)+1 := by exact_mod_cast (show M ≤ c+1 by omega)
    exact (div_le_iff₀ (by positivity : 0 < ε*δ)).mp (hM.le.trans hx)
  have hi := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε*((c:ℝ)+1) by positivity)
  have hi' := mul_le_mul_of_nonneg_right h2 hn
  linarith [mul_nonneg hd.le hn]

end Comparison
