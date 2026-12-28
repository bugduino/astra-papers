import DirectDAG
import DirectDelete
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Explicit parameter choices and the fixed-color lower bound (Proposition 2.1). -/
namespace Comparison.Direct
open Finset
noncomputable section

def threshold (N c : ℕ) : ℕ :=
  ⌈4 * ((c : ℝ) + 1) * (c : ℝ) ^ (c + 1) * Real.log (N : ℝ)⌉₊

def width (N c : ℕ) : ℕ := (2 * threshold N c) ^ c

variable {N c m s k : ℕ}

theorem threshold_pos (hN : 1 < N) (hc : 0 < c) : 0 < threshold N c := by
  have hlog := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  apply Nat.ceil_pos.mpr
  positivity

theorem decay (hN : 1 < N) (hc : 0 < c) (hm : threshold N c ≤ m * c) :
    (1 - 1 / (c : ℝ)^c) ^ m ≤ 1 / (N : ℝ) ^ (4 * (c + 1)) := by
  have hc1 : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc0 : (0 : ℝ) < c := by positivity
  have h0 : 0 ≤ 1 - 1 / (c : ℝ)^c :=
    sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ hc1) (by positivity))
  have h1 : 1 - 1 / (c : ℝ)^c ≤ Real.exp (-(1 / (c : ℝ)^c)) := by
    linarith [Real.add_one_le_exp (-(1 / (c : ℝ)^c))]
  have h2 : 4 * ((c : ℝ) + 1) * (c : ℝ) ^ (c + 1) * Real.log N ≤ (m : ℝ) * c := by
    refine le_trans (Nat.le_ceil _) ?_
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr hm
  have h3 : ((4 * (c + 1) : ℕ) : ℝ) * Real.log N ≤ (m : ℝ) * (1 / (c : ℝ)^c) := by
    push_cast
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hc0
    rw [pow_succ] at h2
    exact le_trans (le_of_eq (by ring)) h2
  calc
    _ ≤ Real.exp (-(1 / (c : ℝ)^c)) ^ m := pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-((m : ℝ) * (1 / (c : ℝ)^c))) := by rw [← Real.exp_nat_mul, mul_neg]
    _ ≤ Real.exp (-(((4 * (c + 1) : ℕ) : ℝ) * Real.log N)) :=
      Real.exp_le_exp.mpr (neg_le_neg h3)
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn, one_div]

theorem budget (hN : 1 < N) (hc : 0 < c) (hcn : c ≤ N)
    (hs : (s : ℝ) * width N c < (N : ℝ) ^ (c + 1)) :
    (s : ℝ) * width N c * (1 / (N : ℝ) ^ (4 * (c + 1))) < 1 / (c : ℝ)^c := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ < (N : ℝ) ^ (c+1) * (c : ℝ)^c := mul_lt_mul_of_pos_right hs (by positivity)
    _ ≤ (N : ℝ) ^ (c+1) * (N : ℝ)^c := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcn) _) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hn (by omega)

theorem width_budget {L : ℝ} (hk : 0 < k) (hN : 0 < N) (hl : (width N c : ℝ) ≤ L)
    (hs : (s : ℝ) * L * (2 * (k : ℝ) / N) ^ (c+1) < k) :
    (s : ℝ) * width N c < (N : ℝ) ^ (c+1) := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpow : (k : ℝ) ≤ (2 * (k : ℝ)) ^ (c+1) := by
    calc
      _ ≤ 2 * (k : ℝ) := by linarith
      _ = (2 * (k : ℝ))^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hs
  apply lt_of_mul_lt_mul_right _ (show (0 : ℝ) ≤ k by positivity)
  rw [mul_comm ((N : ℝ) ^ (c+1))]
  exact lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity))
    hkpow (by positivity) (by have : 0 ≤ L := le_trans (by positivity) hl; positivity)) hs

variable {V : Type} [Fintype V] [DecidableEq V] (C : Circuit (V × V) s)

/-- With the indicated threshold and a small gate budget, at least one
large union must lie inside every k-set. -/
theorem must_hit (hc : 2 ≤ c) (hck : c < k) (hkn : 2 * k ≤ Fintype.card V)
    (hsep : ∀ (K : Finset V) (χ : V → Fin c), K.card = k →
      C.eval (color χ) < C.eval (clique K))
    (hD : 0 < threshold (Fintype.card V) c)
    (hs : (s : ℝ) * width (Fintype.card V) c < (Fintype.card V : ℝ) ^ (c+1))
    (K : Finset V) (hK : K.card = k) :
    ¬∀ a ∈ forbidden C hD c, ¬a ⊆ K := by
  intro haf
  have hn : 1 < Fintype.card V := by omega
  have hc' : 0 < c := by omega
  obtain ⟨χ,hχ⟩ := collision C hD hc K haf _ (by positivity)
    (fun _ hm => decay hn hc' hm) (budget hn hc' (by omega) hs)
  exact (not_le_of_gt (hsep K χ hK)) hχ

/-- Proposition 2.1. The hypotheses only test strict separation of the
minimal positive graphs from the complete multipartite negatives.
All gates in the shared circuit are charged exactly once. -/
theorem direct_lower_bound (hc : 2 ≤ c) (hck : c < k) (hkn : 2 * k ≤ Fintype.card V)
    (hsep : ∀ (K : Finset V) (χ : V → Fin c), K.card = k →
      C.eval (color χ) < C.eval (clique K)) :
    (k : ℝ) / (width (Fintype.card V) c : ℝ)^2 *
      ((Fintype.card V : ℝ) / (2 * k)) ^ (c+1) ≤ s := by
  let N := Fintype.card V
  have hk : 0 < k := by omega
  have hN : 1 < N := by unfold N; omega
  have hD : 0 < threshold (Fintype.card V) c := threshold_pos hN (by omega)
  have hw : 0 < width (Fintype.card V) c := Nat.pow_pos (by omega)
  have hw1 : (1 : ℝ) ≤ width (Fintype.card V) c := by exact_mod_cast hw
  have hu : (width (Fintype.card V) c : ℝ) ≤ (width (Fintype.card V) c : ℝ)^2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) hw1
  apply le_of_not_gt
  intro hlt
  have hcost : (s : ℝ) * (width (Fintype.card V) c : ℝ)^2 *
      (2 * (k : ℝ) / Fintype.card V) ^ (c+1) < k := by
    rw [← inv_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    rw [gt_iff_lt, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hlt
    exact hlt
  have hbudget := width_budget hk (by unfold N at hN; omega) hu hcost
  have hcnt : ((forbidden C hD c).card : ℝ) ≤
      (s : ℝ) * (width (Fintype.card V) c : ℝ)^2 := by
    exact_mod_cast forbidden_bound C hD hc
  obtain ⟨K,hK,haf⟩ := avoids hk hkn (forbidden C hD c) (forbidden_large C hD c)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcnt (by positivity)) hcost)
  exact must_hit C hc hck hkn hsep hD hbudget K hK haf

end
end Comparison.Direct
