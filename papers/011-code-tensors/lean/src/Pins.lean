import Fibers

/-! No asymptotic notation is needed for leakage into the formerly zero
entries of the pin. The finite loss is explicit for arbitrary complex leakage. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate

variable {S Q : Type} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]

def pure (u : S → Q → ℂ) (a : S → Q) : ℂ := ∏ i, u i (a i)

omit [DecidableEq Q] in
theorem pure_mass (u : S → Q → ℂ) :
    mass (pure u) = ∏ i, mass (u i) := by
  unfold mass pure
  rw [Fintype.prod_sum (fun i a => ‖u i a‖^2)]
  simp [norm_prod, prod_pow]

def pinRow (P : Finset S) (a : S → Q) (z : ℂ) (i : S) (b : Q) : ℂ :=
  if i ∈ P then if b = a i then 1 else z else 1

def pin (P : Finset S) (a : S → Q) (z : ℂ) := pure (pinRow P a z)

variable (P : Finset S) (a : S → Q) (z : ℂ)

omit [Fintype S] in
theorem pin_row_mass (i : S) :
    mass (pinRow P a z i) =
      if i ∈ P then 1 + (↑(Fintype.card Q - 1) : ℝ) * ‖z‖^2 else (Fintype.card Q : ℝ) := by
  by_cases hi : i ∈ P
  · rw [if_pos hi,mass,← add_sum_erase _ _ (mem_univ (a i))]
    have h : ∑ x ∈ univ.erase (a i), ‖pinRow P a z i x‖^2 =
        ∑ _x ∈ univ.erase (a i), ‖z‖^2 := by
      exact sum_congr rfl fun x hx => by simp [pinRow, hi,(mem_erase.mp hx).1]
    rw [h,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ]
    simp [pinRow,hi]
  · simp [mass,pinRow,hi]

theorem pin_mass : mass (pin P a z) =
    (1 + (↑(Fintype.card Q - 1) : ℝ) * ‖z‖^2)^P.card *
    (Fintype.card Q : ℝ)^(Fintype.card S - P.card) := by
  rw [pin,pure_mass]
  simp_rw [pin_row_mass]
  rw [prod_ite]
  have h₁ : univ.filter (fun i => i ∈ P) = P := by ext; simp
  have h₂ : univ.filter (fun i => i ∉ P) = Pᶜ := by ext; simp
  rw [h₁,h₂,prod_const,prod_const,card_compl]

omit [Fintype Q] in
theorem pin_agree (x : S → Q) :
    pin P a 0 x = 0 ∨ (pin P a 0 x = 1 ∧ pin P a z x = 1) := by
  by_cases h : ∀ i ∈ P, x i = a i
  · right
    have e (b : ℂ) : pin P a b x = 1 := by
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ P
      · simp [pinRow,hi,h i hi]
      · simp [pinRow,hi]
    exact ⟨e _,e _⟩
  · push_neg at h
    obtain ⟨i,hi,hx⟩ := h
    left
    exact prod_eq_zero (mem_univ i) (by simp [pinRow,hi,hx])

def leakage (Q : Type) [Fintype Q] (p : ℕ) (v : ℂ) :=
  (1 + (↑(Fintype.card Q - 1) : ℝ) * ‖v‖^2)^p - 1

theorem leakage_nn (Q : Type) [Fintype Q] (p : ℕ) (v : ℂ) : 0 ≤ leakage Q p v := by
  unfold leakage
  apply sub_nonneg.mpr
  apply one_le_pow₀
  exact le_add_of_nonneg_right (by positivity)

theorem pin_loss : mass (pin P a z - pin P a 0) = leakage Q P.card z * mass (pin P a 0) := by
  have h : mass (pin P a z - pin P a 0) = mass (pin P a z) - mass (pin P a 0) := by
    unfold mass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rcases pin_agree P a z x with h|⟨h,h'⟩
    · simp [h]
    · simp [h,h']
  rw [h,pin_mass,pin_mass,leakage]
  simp
  ring

theorem cross_diff {A : Type} [Fintype A] (x z y : A → ℂ) :
    cross x y = cross z y + cross (x-z) y := by
  simp [cross, sub_mul, sum_sub_distrib]

theorem pin_cross {B T : Type} [Fintype B] [Fintype T] [Nonempty T]
    (C : Cut (S → Q) T B) (x : B → ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (test : ‖cross (C.up (pin P a 0)) (C.project x)‖^2 ≤
        ε * mass (C.up (pin P a 0)) * mass (C.project x)) :
    ‖cross (pin P a z) (C.compress x)‖^2 ≤
        2 * (ε + leakage Q P.card z) * mass (pin P a z) * mass (C.compress x) := by
  let v := C.compress x
  have e := leakage_nn Q P.card z
  have h := C.pullback (x := pin P a 0) (y := v) test
  have ht := (pow_le_pow_left₀ (norm_nonneg _) (cross_le (pin P a z - pin P a 0) v) 2).trans
    (overlap_sq _ _)
  rw [pin_loss] at ht
  have hm : mass (pin P a 0) ≤ mass (pin P a z) := by
    rw [pin_mass,pin_mass]
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,one_pow,one_mul]
    exact le_mul_of_one_le_left (by positivity) (sub_nonneg.mp e)
  change ‖cross (pin P a z) v‖^2 ≤ 2 * (ε + leakage Q P.card z) * mass (pin P a z) * mass v
  rw [cross_diff _ (pin P a 0)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * (ε + leakage Q P.card z) by positivity)) (mass_nn v)
  apply le_trans _ h₁
  nlinarith [sq_nonneg (‖cross (pin P a 0) v‖ - ‖cross (pin P a z - pin P a 0) v‖)]

theorem pin_error {B T : Type} [Fintype B] [Fintype T] [Nonempty T]
    (C : Cut (S → Q) T B) (x : B → ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (test : ‖cross (C.up (pin P a 0)) (C.project x)‖^2 ≤
        ε * mass (C.up (pin P a 0)) * mass (C.project x)) :
    (1 - 2 * (ε + leakage Q P.card z)) * mass (pin P a z) ≤
        mass (pin P a z - C.compress x) := by
  have hl := leakage_nn Q P.card z
  exact residual (by positivity) (pin_cross P a z C x he test)
end Candidate
