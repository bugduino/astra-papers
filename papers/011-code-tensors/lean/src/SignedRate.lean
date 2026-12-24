import HalfPower
import PolyRate

/-! Reduction from signed full codes to varying partial sets of words.
The size of the fixed alphabet is held constant throughout this limit. -/
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {r : ℕ}

def SignedCap (r : ℕ) {Q : Type} (x : (R → Q) → ℂ) (v : ℝ) : Prop :=
  ∀ C : HalfCode R Q r, ∀ σ : (R → Q) → Bool, ‖∑ y ∈ C.words, marked (σ y) (x y)‖^2 ≤ v

variable [AddCommGroup A] (M : LinearHalf R A r)
include M

theorem LinearHalf.partial_cap {n : ℕ} (x : (R → Fin n → A) → ℂ) {v : ℝ}
    (cap : SignedCap r x v) (D : Finset (R → Fin n → A))
    (h : Separates r (fun x : ↥D => x.val)) :
    (∑ y ∈ D, ‖x y‖)^2 ≤ (packingLoss R A * 2)^2 * v := by
  obtain ⟨C,E⟩ := M.pack D h (fun i => ‖x i‖) (fun _ => norm_nonneg _)
  obtain ⟨σ,S⟩ := signs C.words x
  have B := E.trans (mul_le_mul_of_nonneg_left S packingLoss_pos.le)
  rw [← mul_assoc] at B
  have T := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) B 2
  rw [mul_pow] at T
  exact T.trans (mul_le_mul_of_nonneg_left (cap C σ) (sq_nonneg _))

/-- Allow arbitrary normalized arrays and supports at every power.
The polynomial accounts for types and the fixed constant for thinning. -/
theorem LinearHalf.variable_rate {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (k : ℕ)
    (cert : ∀ᶠ n : ℕ in atTop, ∃ x : (R → Fin n → A) → ℂ,
      SignedCap r x (b^n) ∧ ∃ D : Finset (R → Fin n → A),
      Separates r (fun y : ↥D => y.val) ∧
      a^n ≤ d * ((n:ℝ)+1)^k * (∑ y ∈ D, ‖x y‖)^2) :
    a ≤ b := by
  apply remove_poly ha hb (show 0 ≤ d * (packingLoss R A * 2)^2 by positivity) k
  filter_upwards [cert] with n hn
  obtain ⟨x,cap,D,hD,lo⟩ := hn
  apply lo.trans
  apply (mul_le_mul_of_nonneg_left (M.partial_cap x cap D hD)
    (show 0 ≤ d * ((n:ℝ)+1)^k by positivity)).trans
  exact le_of_eq (by ring)

/-- No loss in the final exponent or constant for a single fixed
partial code and array, including unnormalized and zero arrays. -/
theorem LinearHalf.fixed_rate (D : Finset (R → A))
    (h : Separates r (fun y : ↥D => y.val)) (x : (R → A) → ℂ)
    {b : ℝ} (hb : 0 ≤ b)
    (cap : ∀ᶠ n : ℕ in atTop, SignedCap r (tensorEntries x n) (b^n)) :
    (∑ y ∈ D, ‖x y‖)^2 ≤ b := by
  apply M.variable_rate (sq_nonneg _) hb (show (0:ℝ) ≤ 1 by norm_num) 0
  filter_upwards [cap] with n hn
  refine ⟨_,hn,repeated D n,power_separates D h n,?_⟩
  rw [repeated_sum,pow_zero,one_mul,one_mul,← pow_mul,← pow_mul,mul_comm 2]

end Candidate
