import Composition

/-! Uniformity of the application in Stage 540. The threshold is chosen
after the exponent but before the prices, cut, code and outer polynomial. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical

theorem split_budget {c : ℝ} (hc : 0 < c) :
    ∃ H : ℕ, ∀ h : ℕ, H ≤ h → 2^(2*Nat.sqrt h) ≤ ⌊((2^(2*h) : ℕ) : ℝ)^c⌋₊ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  refine ⟨k*k,?_⟩
  intro h hh
  have t : k ≤ Nat.sqrt h := Nat.le_sqrt.mpr hh
  have one : (1:ℝ) ≤ (h.sqrt : ℝ)*c :=
    (div_le_iff₀ hc).mp (hk.le.trans (Nat.cast_le.mpr t))
  have s : (h.sqrt : ℝ) * h.sqrt ≤ h := by exact_mod_cast Nat.sqrt_le h
  have hs : (h.sqrt : ℝ) ≤ (h : ℝ)*c := by
    calc
      _ = (h.sqrt : ℝ)*1 := (mul_one _).symm
      _ ≤ (h.sqrt : ℝ)* (h.sqrt*c) := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right s hc.le
  apply Nat.le_floor
  rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

def Goal540Poly : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ c : ℝ, 0 < c ∧ ∃ t₀ h₀ : ℕ, 2 ≤ t₀ ∧
    ∀ h : ℕ, h₀ ≤ h →
    let r := Nat.sqrt h
    let q := 2 ^ (2*h)
    ∀ (C : HalfCode (Fin (2*r)) (Fin q) r) (t : ℕ) (I : Finset (Fin (2*r))),
       t₀ ≤ t → I.card + t = r →
       ∀ (u : I → Fin q → ℂ) (x : ↥Iᶜ → Fin q → ℂ)
         (F : ℕ → Poly (↥Iᶜ × Fin q)) (n : ℕ),
       Arithmetic ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(c*t)⌋₊ (measured (F 0)) →
       (1-(q : ℝ)^((-2*c) / Real.sqrt (Real.log (2*t)))) * ‖MvPolynomial.constantCoeff (F 1)‖^2 *
         ((q : ℝ)^t * ∏ i, mass (u i)) ≤
         mass (measured (composed F (n+1) (C.deltaZ u x)))

theorem from539 (prior : Goal539) : Goal540Poly := by
  intro A hA
  obtain ⟨c,hc,t₀,h₀,ht₀,H⟩ := prior A hA
  obtain ⟨h₁,HH⟩ := split_budget hc
  refine ⟨c,hc,t₀,max h₀ h₁,ht₀,?_⟩
  intro h hh r q C t I ht hi u x F n hf
  have hc' : Fintype.card ↥Iᶜ = 2*r - I.card := by
    rw [Fintype.card_coe,card_compl,C.size]
  haveI : Nonempty ↥Iᶜ := Fintype.card_pos_iff.mp (by omega)
  have hk : 2^Fintype.card ↥Iᶜ ≤ ⌊(q : ℝ)^c⌋₊ :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show Fintype.card ↥Iᶜ ≤ 2*r by omega)).trans
      (HH h ((le_max_right _ _).trans hh))
  have comp := H h ((le_max_left _ _).trans hh) C t I ht hi
  have E := C.composed_signal (I := I) (by omega) (by positivity) comp hk u x F n hf
  rw [Fintype.card_fin,show r-I.card = t by omega] at E
  exact E
end Candidate
