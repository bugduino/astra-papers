import Headline
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical

def largeBudget (q t : ℕ) (ε : ℝ) :=
  ⌊(q : ℝ)^(((1:ℝ)/2 - ε) * Real.sqrt (2*(t:ℝ)))⌋₊

def rankBudget (q : ℕ) (ε : ℝ) := ⌊(q : ℝ)^(1 - ε)⌋₊

/-- On 2t rows only, with one circuit and a total number of cut products. -/
def LargeMoving : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ β : ℝ, 0 < β ∧ ∃ t₀ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h → ∀ t : ℕ, t₀ ≤ t → t ≤ Nat.sqrt h →
    let q := 2^(2*h)
    MixedMovingBound (Fin q) t (largeBudget q t ε) 1 (rankBudget q ε)
      ((q:ℝ)^(-β / width t) * (q:ℝ)^t)

/-- Special case of Theorem 1.3 with one growing circuit, no additional small circuits
and uniform per-cut rank. -/
def LargeContraction : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ c : ℝ, 0 < c ∧ ∃ t₀ h₀ : ℕ, 2 ≤ t₀ ∧
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2^(2*h)
    ∀ (C : HalfCode (Fin (2*r)) (Fin q) r) (t : ℕ) (I : Finset (Fin (2*r))),
      t₀ ≤ t → I.card + t = r →
      ∀ (u : ↥I → Fin q → ℂ) (x : ArrayOn ↥Iᶜ (Fin q)),
        x ∈ closure (Joined (largeBudget q t ε) 1 (PerCut (fun _ => rankBudget q ε))) →
        overlap (C.contract I (pure u)) x ^ 2 ≤
          (q:ℝ)^((-2*c) / width t) * mass (C.contract I (pure u)) * mass x

theorem absorb_large {q n : ℕ} (hq : 1 ≤ (q:ℝ)) {a b k : ℝ}
    (hn : n ≤ ⌊(q:ℝ)^k⌋₊) (ha : k + a ≤ b) :
    n * ⌊(q:ℝ)^a⌋₊ ≤ ⌊(q:ℝ)^b⌋₊ := by
  have pos := zero_lt_one.trans_le hq
  apply Nat.le_floor
  rw [Nat.cast_mul]
  have h1 : (n : ℝ) ≤ (q:ℝ)^k := (Nat.cast_le.mpr hn).trans (Nat.floor_le (by positivity))
  have h2 : (↑⌊(q:ℝ)^a⌋₊ : ℝ) ≤ (q:ℝ)^a := Nat.floor_le (by positivity)
  apply (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans
  rw [← Real.rpow_add pos]
  exact Real.rpow_le_rpow_of_exponent_le hq ha

theorem large_contraction (moving : LargeMoving) : LargeContraction := by
  intro ε he he'
  obtain ⟨β,hβ,t₀,h₀,H⟩ := moving (ε/2) (by linarith) (by linarith)
  let c := min β ε / 64
  have hc : 0 < c := by unfold c; positivity
  have cb : 32*c ≤ β := by have := min_le_left β ε; unfold c; linarith
  have ce : 31*c ≤ ε/2 := by have := min_le_right β ε; unfold c; linarith
  obtain ⟨t₁,hw⟩ := eventually_atTop.mp width_large
  obtain ⟨h₁,hcube⟩ := eventually_atTop.mp (cube_small hc)
  obtain ⟨h₂,hs⟩ := split_budget (half_pos he)
  refine ⟨c,hc,max (max t₀ t₁) 2,max (max h₀ h₁) (max h₂ 6),by omega,?_⟩
  intro h hh r q C t I ht hi
  have T : t ≤ Nat.sqrt h := by unfold r at hi; omega
  have w := hw t (by omega)
  have size := large_scale hc (by omega : 1 ≤ t) T w (hcube h (by omega))
  let x := scaleAt h t c
  obtain ⟨hx,hj,h12,h2,hl⟩ := scale_estimates (by omega : 6 ≤ h) hi size
  have one : 1 ≤ (q:ℝ) := by
    exact_mod_cast one_le_pow₀ (n := 2*h) (by decide : (1:ℕ) ≤ 2)
  have pos := zero_lt_one.trans_le one
  have xp : 0 < x := by unfold x; linarith
  have pay : 2^(2*r) ≤ ⌊(q:ℝ)^(ε/2)⌋₊ := hs h (by omega)
  have cuts : 2^Fintype.card ↥Iᶜ * rankBudget q ε ≤ rankBudget q (ε/2) := by
    apply absorb_large one _ (show ε/2 + (1-ε) ≤ 1-ε/2 by linarith)
    apply le_trans _ pay
    apply Nat.pow_le_pow_right (by decide)
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have cost : 3^I.card * largeBudget q t ε ≤ largeBudget q t (ε/2) := by
    have u : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have e : 1 ≤ Real.sqrt (2*(t:ℝ)) := Real.one_le_sqrt.mpr (by linarith)
    unfold largeBudget
    apply absorb_large one (k := ε/2)
    · apply le_trans _ pay
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) I.card).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    · nlinarith
  let B := rankBudget q (ε/2)
  have hB : (B:ℝ) * x^31 ≤ (q:ℝ) := by
    have b : (B:ℝ) ≤ (q:ℝ)^(1-ε/2) := Nat.floor_le (by positivity)
    change (B:ℝ) * ((q:ℝ) ^ (c / width t))^31 ≤ (q:ℝ)
    apply (mul_le_mul_of_nonneg_right b (by positivity)).trans
    rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_add pos]
    have wc := div_le_self hc.le w
    exact (Real.rpow_le_rpow_of_exponent_le one
      (by push_cast; linarith : 1-ε/2+c / width t * ((31:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  obtain ⟨d,hd,E⟩ := mixed_slack hx hj h12 h2 hl (by unfold q; positivity : 0 < q) hB
  have a : (q:ℝ)^(-β / width t) ≤ (x^32)⁻¹ := by
    rw [show (x^32)⁻¹ = _ from scale_power h t c 32]
    apply Real.rpow_le_rpow_of_exponent_le one
    exact div_le_div_of_nonneg_right (by push_cast; linarith) (by linarith)
  have e : (x^2)⁻¹ = (q:ℝ)^((-2*c) / width t) := by
    simpa only [Nat.cast_ofNat] using scale_power h t c 2
  have hv : 0 ≤ (x^32)⁻¹ * (q:ℝ)^t := by positivity
  apply small_cuts C I _ cuts
  apply C.finite539 (by omega : 1 ≤ t) hi hd hv
  · intro L fi de sz y hy
    have hp := H h (by omega) t (by omega) T L sz y (enlarge_joined cost le_rfl le_rfl hy)
    intro D sep
    exact (hp D sep).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right a (by positivity)) (mass_nn _))
  · rw [Fintype.card_fin,← e]
    exact E
  · rw [Fintype.card_fin,← e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact one_div_le_one_div_of_le (pow_pos xp 2)
      (pow_le_pow_right₀ (show 1 ≤ x by linarith) (by decide : 2 ≤ 32)) |>
        (fun h => by simpa only [one_div] using h)
end Candidate
