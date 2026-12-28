import Matching
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Reduction from the matching DAG theorem to the circuit gap. -/
noncomputable section
namespace Comparison.Matching
open Filter Real

def TriangleMatching :=
  ∀ (b : ℕ), 2 ≤ b → ∀ c δ : ℝ, 0 < c → 0 < δ → δ < 1 →
    ∀ᶠ N : ℕ in atTop, ∀ R : ℝ, (N:ℝ)^c ≤ R → R ≤ (N:ℝ)^2 → MatchAt N b R δ

theorem absorb {η δ : ℝ} (hd : δ < η) (he : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(1-η) + 2 ≤ ((n:ℝ)/Real.exp 1)^(1-δ) := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^(η-δ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hd)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_ge_atTop (3*(Real.exp 1)^(1-δ))),
    eventually_ge_atTop 1] with n hn hn'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hp : (0:ℝ) < n := by linarith
  have h1 : (1:ℝ) ≤ (n:ℝ)^(1-η) := one_le_rpow hn1 (by linarith)
  rw [div_rpow hp.le (Real.exp_pos 1).le,le_div_iff₀ (by positivity)]
  conv_rhs => rw [show 1-δ = (1-η)+(η-δ) by ring,Real.rpow_add hp]
  calc
    _ ≤ (3*(n:ℝ)^(1-η)) * Real.exp 1 ^ (1-δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (n:ℝ)^(1-η) * (3*(Real.exp 1)^(1-δ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

theorem radial :
    ∀ᶠ n : ℕ in atTop, ((↑(2*n:ℕ)):ℝ)^(1/2:ℝ) ≤ n/Real.exp 1 ∧
        (n:ℝ)/Real.exp 1 ≤ ((↑(2*n:ℕ)):ℝ)^2 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*(Real.exp 1)^2)),eventually_ge_atTop 1] with n hn hn'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  push_cast
  constructor
  · rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [div_pow,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ n by positivity)]
  · exact (div_le_self (by positivity) he).trans (by nlinarith)

theorem gap_from_triangle (th : TriangleMatching) {γ η : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (he : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (C : Circuit (Fin n × Fin n) s),
      Separates γ C → (2:ℝ)^((n:ℝ)^(1-η)) ≤ s := by
  let δ := min η 1 / 2
  have hpos := lt_min he (by norm_num : (0:ℝ) < 1)
  have hlo : 0 < δ := by unfold δ; linarith
  have hhi : δ < min η 1 := by unfold δ; linarith
  obtain ⟨b,hb⟩ := exists_nat_gt (4/γ)
  have hb' : (4:ℝ) ≤ γ*b := by rw [mul_comm]; exact (div_lt_iff₀ hg).mp hb |>.le
  have hb2 : 2 ≤ b := by
    have hh := mul_le_mul_of_nonneg_right hg'.le (Nat.cast_nonneg (α := ℝ) b)
    exact_mod_cast (show (2:ℝ) ≤ b by linarith)
  have hh := th b hb2 (1/2) δ (by norm_num) hlo (hhi.trans_le (min_le_right _ _))
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => show n ≤ 2*n by omega) tendsto_id
  filter_upwards [absorb hhi (min_le_right _ _),radial,ht.eventually hh,
    eventually_ge_atTop 1] with n ha hr h hn
  intro s C hc
  have hs := finite_gap hn hg hb' C hc (h _ hr.1 hr.2)
  have h2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha).trans hs
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_two] at h2
  have h1 : 1 ≤ (2:ℝ)^((n:ℝ)^(1-min η 1)) := one_le_rpow (by norm_num) (by positivity)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Real.rpow_le_rpow_of_exponent_le hn' (sub_le_sub_left (min_le_left η 1) 1)))
  linarith

end Comparison.Matching
