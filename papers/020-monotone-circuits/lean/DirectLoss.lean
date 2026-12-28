import DirectSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Fixed-color asymptotics. Logs are natural, so every ratio of
logarithms is unchanged by conversion to base two. -/
namespace Comparison.Direct
open Finset Filter Real
noncomputable section

def coeff (c : ℕ) : ℝ := 4 * ((c : ℝ) + 1) * (c : ℝ) ^ (c+1) + 1

variable {N k c s : ℕ}

theorem threshold_upper (h : 1 ≤ log (N : ℝ)) :
    (threshold N c : ℝ) ≤ coeff c * log N := by
  unfold threshold coeff
  have hn : 0 ≤ log (N : ℝ) := by linarith
  refine le_trans (Nat.ceil_lt_add_one (by positivity)).le ?_
  rw [add_mul,one_mul]
  exact add_le_add_left h _

def logLoss (c : ℕ) :=
  (2 * (c : ℝ)) * (log (2 * coeff c) + 1) + ((c : ℝ)+1) * log 2

theorem logLoss_pos (c : ℕ) : 0 < logLoss c := by
  have hf : 1 ≤ 2 * coeff c := by
    unfold coeff
    linarith [show 0 ≤ 4 * ((c : ℝ) + 1) * (c : ℝ)^(c+1) by positivity]
  have h := log_nonneg hf
  have hl := log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold logLoss
  positivity

theorem log_loss (hN : 1 < N) (hc : 0 < c) (h : 1 ≤ log (log N)) (hn : 1 ≤ log N) :
    2 * log (width N c) + ((c : ℝ)+1) * log 2 ≤ logLoss c * log (log N) := by
  have hd := threshold_pos hN hc
  have hf : 1 ≤ 2 * coeff c := by
    unfold coeff
    linarith [show 0 ≤ 4 * ((c : ℝ) + 1) * (c : ℝ)^(c+1) by positivity]
  have hz : (0 : ℝ) < log N := by linarith
  have hA := log_le_log (show (0 : ℝ) < 2 * threshold N c by positivity)
    (mul_le_mul_of_nonneg_left (threshold_upper hn) (by norm_num))
  rw [← mul_assoc,log_mul (by linarith : 2 * coeff c ≠ 0) hz.ne'] at hA
  have hB := le_mul_of_one_le_right (log_nonneg hf) h
  have hC := le_mul_of_one_le_right (log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)) h
  unfold width logLoss
  push_cast
  rw [log_pow]
  calc
    _ ≤ 2 * c * ((log (2 * coeff c) + 1) * log (log N)) +
        ((c : ℝ)+1) * (log 2 * log (log N)) := by
      rw [← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_left hC (by positivity))
    _ = _ := by ring

variable {V : Type} [Fintype V] [DecidableEq V] (C : Circuit (V × V) s)

/-- Explicit O_c(log log N) loss from the logarithmic main term,
uniform in k. -/
theorem logarithmic_bound (hc : 2 ≤ c) (hck : c < k) (hkn : 2 * k ≤ Fintype.card V)
    (hsep : ∀ (K : Finset V) (χ : V → Fin c), K.card = k →
      C.eval (color χ) < C.eval (clique K))
    (h : 1 ≤ log (log (Fintype.card V))) (hn : 1 ≤ log (Fintype.card V)) :
    log k + ((c : ℝ)+1) * log ((Fintype.card V : ℝ) / k)
      - logLoss c * log (log (Fintype.card V)) ≤ log s := by
  have hk : 0 < k := by omega
  have hN : 1 < Fintype.card V := by omega
  have hD := threshold_pos hN (show 0 < c by omega)
  have hw : 0 < width (Fintype.card V) c := Nat.pow_pos (by omega)
  have hlow := log_le_log (by positivity) (direct_lower_bound C hc hck hkn hsep)
  rw [log_mul (by positivity) (by positivity),log_pow,
    log_div (by positivity) (by positivity), log_pow,
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hlow
  rw [log_div (by positivity) (by positivity)]
  push_cast at hlow
  linarith [log_loss hN (show 0 < c by omega) h hn]

theorem log_ratio (hk : 0 < k) (hN : 0 < N) (δ : ℝ)
    (h : (k : ℝ) ≤ (N : ℝ) ^ (1-δ)) :
    δ * log N ≤ log ((N : ℝ) / k) := by
  have he := log_le_log (by positivity) h
  rw [log_rpow (by positivity)] at he
  rw [log_div (by positivity) (by positivity)]
  linarith

theorem log_small (c : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ log N ∧ 1 ≤ log (log N) ∧
      logLoss c * log (log N) ≤ ε * (δ * log N) := by
  have ht := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hc := logLoss_pos c
  have hv := (hl.comp ht).eventually_le_const
    (show 0 < ε * δ / logLoss c by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1), hv] with N hn hn' hv'
  change 1 ≤ log N at hn
  change log (log N) ^ 1 / (1 * log N + 0) ≤ _ at hv'
  rw [pow_one,one_mul,add_zero, div_le_div_iff₀ (by linarith) hc] at hv'
  exact ⟨hn,hn',by linarith⟩

/-- For every fixed c, the logarithmic lower bound has arbitrarily
small relative error uniformly over the allowed range of k. -/
theorem fixed_asymptotic (hc : 2 ≤ c) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = N → ∀ {s k : ℕ} (C : Circuit (V × V) s), c < k →
      (k : ℝ) ≤ (N : ℝ) ^ (1-δ) →
      (∀ (K : Finset V) (χ : V → Fin c), K.card = k →
        C.eval (color χ) < C.eval (clique K)) →
      log k + (((c : ℝ)+1) - ε) * log ((N : ℝ)/k) ≤ log s := by
  have ht := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [log_small c hd he, eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop (log 2 / δ))] with N h hN hn V _ _ hV s k C hck hkn hsep
  have hk : 0 < k := by omega
  have hN' : 0 < N := by omega
  have hr := log_ratio hk hN' δ hkn
  have hlarge : log 2 ≤ δ * log N := by
    change log 2 / δ ≤ log N at hn
    rw [div_le_iff₀ hd] at hn
    linarith
  have h2 : (2 : ℝ) ≤ (N : ℝ) / k :=
    (log_le_log_iff (by norm_num) (by positivity)).mp (hlarge.trans hr)
  have hkn' : 2 * k ≤ Fintype.card V := by
    rw [hV]
    exact_mod_cast (le_div_iff₀ (by positivity)).mp h2
  obtain ⟨hn1,hn2,hcost⟩ := h
  have hl := logarithmic_bound C hc hck hkn' hsep (by rwa [hV]) (by rwa [hV])
  rw [hV] at hl
  linarith [mul_le_mul_of_nonneg_left hr he.le]

/-- At c = 2 every k ≤ M√N (M fixed, N large) satisfies the sharpened
lower bound Ω_M(N² / log³ N). -/
theorem bipartite_asymptotic {M : ℝ} (hm : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = N → ∀ {s k : ℕ} (C : Circuit (V × V) s), 2 < k →
      (k : ℝ) ≤ M * √(N : ℝ) →
      (∀ (K : Finset V) (χ : V → Fin 2), K.card = k →
        C.eval (color χ) < C.eval (clique K)) →
      (N : ℝ)^2 / (25 * 2^3 * 97^3 * M^2 * log N ^ 3) ≤ s := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2,
    hl.eventually_le_const (show 0 < 1 / (194 * M)^2 by positivity)]
    with N hn hN hl' V _ _ hV s k C hk hkm hsep
  change 1 ≤ log N at hn
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hk0 : 0 < k := by omega
  have hlog : 0 < log N := by linarith
  have hd : (threshold N 2 : ℝ) ≤ 97 * log N := by
    have h := threshold_upper (c := 2) hn
    norm_num [coeff] at h
    exact h
  have hd0 : 1 ≤ (threshold N 2 : ℝ) := by
    exact_mod_cast threshold_pos (show 1 < N by omega) (show 0 < 2 by decide)
  change log N ^ 2 / (1 * (N : ℝ) + 0) ≤ 1 / (194 * M)^2 at hl'
  rw [one_mul, add_zero, div_le_div_iff₀ hN0 (by positivity), one_mul] at hl'
  have hsq : (k : ℝ)^2 ≤ M^2 * N := by
    simpa only [mul_pow,sq_sqrt hN0.le] using pow_le_pow_left₀ (by positivity) hkm 2
  have hp : 2 * (k : ℝ) * threshold N 2 ≤ N := by
    refine le_trans (mul_le_mul_of_nonneg_left hd (by positivity)) ?_
    apply le_of_sq_le_sq _ hN0.le
    have hu := mul_le_mul_of_nonneg_left hl' hN0.le
    have hv := mul_le_mul_of_nonneg_right hsq (sq_nonneg (194 * log N))
    nlinarith
  have hkn : 2 * k ≤ Fintype.card V := by
    rw [hV]
    exact_mod_cast (le_mul_of_one_le_right (by positivity) hd0).trans hp
  have hlower := sharper_bound C (le_refl 2) hk hkn hsep (by
    rw [hV,div_mul_eq_mul_div,div_le_one hN0]; exact hp)
  rw [hV] at hlower
  refine le_trans ?_ hlower
  have hcube := pow_le_pow_left₀ (by positivity) hd 3
  have hh := mul_le_mul hsq hcube (by positivity) (by positivity)
  have hD0 : (0 : ℝ) < threshold N 2 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (N : ℝ)^2 * k by positivity)]

end
end Comparison.Direct
