import DirectMinimum

/-! Uniform upper estimates and the fixed-color minimum, independent of
any lifting theorem. Natural logarithms are used internally, cancelling
in the normalized errors. -/
namespace Comparison.Direct
open Finset Filter Real
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {N k c s : ℕ} {bo ex : Bool}
    {δ ε : ℝ}

def scale (N k c : ℕ) := ((c : ℝ)+1) * log ((N : ℝ)/k)

/-- The absolute normalized discrepancy from the main term. -/
def error (N k c s : ℕ) :=
  |log (s : ℝ) - (log k + scale N k c)| / scale N k c

theorem large_ratio (hd : 0 < δ) (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0 < k → (k : ℝ) ≤ (N : ℝ)^(1-δ) →
      2*k ≤ N ∧ 0 < log ((N : ℝ)/k) ∧ L ≤ log ((N : ℝ)/k) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (max L (log 2) / δ)),
    eventually_ge_atTop 1] with N h hN k hk hkn
  change max L (log 2) / δ ≤ log N at h
  have hr := log_ratio hk hN δ hkn
  rw [div_le_iff₀ hd,mul_comm,max_le_iff] at h
  have h2 := h.2.trans hr
  have h2' := (log_le_log_iff (by norm_num) (by positivity)).mp h2
  exact ⟨by exact_mod_cast (le_div_iff₀ (by positivity)).mp h2',
    (log_pos (by norm_num : (1:ℝ) < 2)).trans_le h2, h.1.trans hr⟩

theorem minimum_pos (hc : 2 ≤ c) (hck : c < k) (hkn : 2*k ≤ Fintype.card V)
    (bo ex : Bool) (he : ex = true → k = c+1) :
    (0 : ℝ) < minimum V k c bo ex := by
  have hk : 0 < k := by omega
  have hn : 1 < Fintype.card V := by omega
  have hD := threshold_pos hn (show 0 < c by omega)
  have hw : 0 < width (Fintype.card V) c := Nat.pow_pos (by omega)
  exact lt_of_lt_of_le (by positivity) (minimum_lower V hc hck hkn bo ex he)

theorem minimum_log_upper (hc : 2 ≤ c) (hck : c < k) (hkn : 2*k ≤ Fintype.card V)
    (bo ex : Bool) (he : ex = true → k = c+1) :
    log (minimum V k c bo ex) ≤ log k +
      ((c : ℝ)+1) * (log upperConstant + log ((Fintype.card V : ℝ)/k)) := by
  have hk : 0 < k := by omega
  have hn : 0 < Fintype.card V := by omega
  have hu : 0 < upperConstant := by unfold upperConstant; positivity
  have h := log_le_log (minimum_pos hc hck hkn bo ex he)
    (minimum_upper V hc hck (by omega) bo ex he).2
  rw [mul_div_assoc,log_mul (by positivity) (by positivity),log_pow,
    log_mul hu.ne' (by positivity)] at h
  push_cast at h
  exact h

theorem uniform_upper (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = N → ∀ {c k : ℕ}, 2 ≤ c → c < k →
      (k : ℝ) ≤ (N : ℝ)^(1-δ) → ∀ bo ex : Bool, (ex = true → k = c+1) →
      log (minimum V k c bo ex) ≤ log k + (1+ε) * scale N k c := by
  filter_upwards [large_ratio hd (log upperConstant / ε)] with N h V _ _ hV c k hc hck hkn bo ex hex
  obtain ⟨hh,_,hU⟩ := h k (by omega) hkn
  have hu := minimum_log_upper hc hck (show 2*k ≤ Fintype.card V by rwa [hV]) bo ex hex
  rw [hV] at hu
  rw [div_le_iff₀ he] at hU
  refine hu.trans (add_le_add_left ?_ _)
  unfold scale
  rw [← mul_assoc, mul_comm (1+ε), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem estimate_error (hs : 0 < scale N k c)
    (hl : log k + (1-ε) * scale N k c ≤ log s)
    (hu : log s ≤ log k + (1+ε) * scale N k c) :
    error N k c s ≤ ε := by
  rw [error,div_le_iff₀ hs,abs_le]
  constructor <;> linarith

/-- Uniform in k, including both circuit models. No lifting hypothesis
is necessary for any fixed number of colors. -/
theorem fixed_minimum (hc : 2 ≤ c) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = N → ∀ {k : ℕ}, c < k → (k : ℝ) ≤ (N : ℝ)^(1-δ) →
      ∀ bo ex : Bool, (ex = true → k = c+1) →
      error N k c (minimum V k c bo ex) ≤ ε := by
  filter_upwards [uniform_upper hd he, large_ratio hd 1, fixed_asymptotic hc hd he]
    with N hu hr hl V _ _ hV k hck hk bo ex hex
  obtain ⟨hkn,hpos,_⟩ := hr k (by omega) hk
  obtain ⟨C,hC⟩ := (minimum_upper V hc hck (by rw [hV]; omega) bo ex hex).1
  have h := hl hV C hck hk (hC.separates hck)
  refine estimate_error (by unfold scale; positivity) ?_ (hu hV hc hck hk bo ex hex)
  unfold scale
  linarith [mul_nonneg (show 0 ≤ ε * c by positivity) hpos.le]

theorem log_binomial (hk : 0 < k) (hkn : k ≤ N) :
    (k : ℝ) * log ((N : ℝ)/k) ≤ log (N.choose k) ∧
    log (N.choose k) ≤ (k : ℝ) * (1 + log ((N : ℝ)/k)) := by
  have hn : 0 < N := by omega
  have hpos := Nat.choose_pos hkn
  have hl := log_le_log (by positivity) (binomial_lower hk hkn)
  have hu := log_le_log (by positivity) (binomial_upper N hk)
  rw [log_pow] at hl
  rw [mul_div_assoc,log_pow,log_mul (exp_pos _).ne' (by positivity),log_exp] at hu
  exact ⟨hl,hu⟩

/-- Both the promise and the exact problem admit a circuit with
logarithmic size at most (1+ε) times log binom(N,k). -/
theorem binomial_upper_limit (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V],
      Fintype.card V = N → ∀ {k : ℕ}, 3 ≤ k → (k : ℝ) ≤ (N : ℝ)^(1-δ) →
      ∀ bo ex : Bool, 0 < log (N.choose k) ∧
      log (minimum V k (k-1) bo ex) / log (N.choose k) ≤ 1+ε := by
  filter_upwards [large_ratio hd (log 4 / ε)] with N h V _ _ hV k hk hkn bo ex
  obtain ⟨h2,hpos,hl⟩ := h k (by omega) hkn
  have hk0 : 0 < k := by omega
  have hlow := (log_binomial hk0 (show k ≤ N by omega)).1
  have hbp : 0 < log (N.choose k) := lt_of_lt_of_le (by positivity) hlow
  have hmin := minimum_pos (show 2 ≤ k-1 by omega) (by omega : k-1 < k)
    (show 2*k ≤ Fintype.card V by rw [hV]; omega) bo ex (by intro; omega)
  have hu : (minimum V k (k-1) bo ex : ℝ) ≤ (N.choose k : ℝ) * 4 ^ k := by
    have h' := (minimum_exact_upper V hk0 bo ex).trans
      (Nat.mul_le_mul_left _ (part_gate_cost k))
    rw [hV] at h'
    exact_mod_cast h'
  have hu' := log_le_log hmin hu
  have hn : 0 < N.choose k := Nat.choose_pos (by omega)
  rw [log_mul (by positivity) (by positivity), log_pow] at hu'
  rw [div_le_iff₀ he] at hl
  refine ⟨hbp, (div_le_iff₀ hbp).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hlow he.le]

/-- Passing from k log(N/k) to log binom(N,k) costs only a vanishing
relative error. -/
theorem binomial_lower_ratio (hk : 0 < k) (hkn : k ≤ N)
    (hr : 0 < log ((N : ℝ)/k)) (he : 0 < ε)
    (hl : 2 / ε ≤ log ((N : ℝ)/k))
    (h : (1 - ε/2) * k * log ((N : ℝ)/k) ≤ log s) :
    1-ε ≤ log s / log (N.choose k) := by
  obtain ⟨hb1,hb2⟩ := log_binomial hk hkn
  have hp : 0 < log (N.choose k) := lt_of_lt_of_le (by positivity) hb1
  rw [le_div_iff₀ hp]
  rw [div_le_iff₀ he] at hl
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hb1 he.le]

end
end Comparison.Direct
