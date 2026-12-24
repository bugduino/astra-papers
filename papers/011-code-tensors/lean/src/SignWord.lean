import Arrays
noncomputable section
namespace Candidate
open Finset
variable {I : Type}

def chooseSign (v : ℝ) : Bool := decide (0 ≤ v)

def marked (b : Bool) (x : ℂ) := if b then x else -x

theorem signs (s : Finset I) (x : I → ℂ) :
    ∃ σ : I → Bool, ∑ i ∈ s, ‖x i‖ ≤ 2 * ‖∑ i ∈ s, marked (σ i) (x i)‖ := by
  let a (i) := chooseSign (x i).re
  let b (i) := chooseSign (x i).im
  have E : ∑ i ∈ s, ‖x i‖ ≤ (∑ i ∈ s, |(x i).re|) + ∑ i ∈ s, |(x i).im| := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => Complex.norm_le_abs_re_add_abs_im _
  have P : ∑ i ∈ s, |(x i).re| ≤ ‖∑ i ∈ s, marked (a i) (x i)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ (x i).re
    · simp [marked, a, chooseSign, h, abs_of_nonneg h]
    · simp [marked, a, chooseSign, h, abs_of_neg (not_le.mp h)]
  have Q : ∑ i ∈ s, |(x i).im| ≤ ‖∑ i ∈ s, marked (b i) (x i)‖ := by
    apply le_trans _ (Complex.im_le_norm _)
    rw [Complex.im_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    by_cases h : 0 ≤ (x i).im
    · simp [marked, b, chooseSign, h, abs_of_nonneg h]
    · simp [marked, b, chooseSign, h, abs_of_neg (not_le.mp h)]
  rcases le_total (∑ i ∈ s, |(x i).re|) (∑ i ∈ s, |(x i).im|) with h | h
  · exact ⟨b,by linarith⟩
  · exact ⟨a,by linarith⟩

end Candidate
