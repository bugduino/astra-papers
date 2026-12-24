import LogGap
import RefCode

/-! The normalized Stage 534 inequality and the unnormalized partial
test in Stage 535. Both reduce to the same full signed estimate. -/
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical
variable {R A B : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {r : ℕ}

def joint_gap (r : ℕ) (x : (R → A) × B → ℂ) (Q g W : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ z : (Fin n → B) → ℂ, FullGap r n (contractAux (auxTensor x n) z) Q g W

omit [DecidableEq A] in
theorem tensorEntries_mass (x : (R → A) → ℂ) (n : ℕ) :
    mass (tensorEntries x n) = mass x ^ n := by
  let e : (Fin n → R → A) ≃ (R → Fin n → A) :=
    ⟨fun y i b => y b i,fun y b i => y i b,fun _ => rfl,fun _ => rfl⟩
  have E := Fintype.prod_sum (κ := fun _ : Fin n => R → A)
    (fun (_ : Fin n) i => ‖x i‖^2)
  rw [prod_const,card_univ,Fintype.card_fin] at E
  unfold mass
  rw [← Equiv.sum_comp e,E]
  apply sum_congr rfl
  intro i _
  simp [tensorEntries,e,norm_prod,prod_pow]

variable [AddCommGroup A] (M : LinearHalf R A r)
include M

theorem LinearHalf.stationary_gap (v x : (R → A) × B → ℂ)
    {Q g W : ℝ} (hw : 0 < W) (hq : 0 < Q) (hx : mass x = 1)
    (hu : unique_aux r v) (hf : bounded_marginal r v Q⁻¹)
    (ho : 0 < overlap v x ^ 2) (test : joint_gap r x Q g W) :
    g ≤ W * bits (1 / overlap v x ^ 2) := by
  have hp : 0 < penalty g W := Real.exp_pos _
  have cert : StationaryCap r x (Q / penalty g W) := by
    filter_upwards [test] with n hn
    intro z
    exact (hn z).cap hw hq
  have E := M.stationary_array v x (inv_pos.mpr hq).le (div_pos hq hp).le hu hf cert
  rw [hx,mul_one,← mul_div_assoc,inv_mul_cancel₀ hq.ne'] at E
  exact (gap_iff hw one_pos ho).mpr E

theorem LinearHalf.partial_gap (D : Finset (R → A)) (h : Separates r (fun y : ↥D => y.val))
    (x : (R → A) → ℂ) {Q g W : ℝ} (hw : 0 < W) (hq : 0 < Q) (hx : 0 < mass x)
    (ho : 0 < (∑ y ∈ D, ‖x y‖)^2)
    (test : ∀ᶠ n : ℕ in atTop, FullGap r n (tensorEntries x n) Q g W) :
    g ≤ W * bits (Q * mass x / (∑ y ∈ D, ‖x y‖)^2) := by
  have hp : 0 < penalty g W := Real.exp_pos _
  apply (gap_iff hw (mul_pos hq hx) ho).mpr
  rw [← div_mul_eq_mul_div]
  apply M.fixed_rate D h x (by positivity)
  filter_upwards [test] with n hn
  rw [mul_pow,← tensorEntries_mass]
  exact hn.cap hw hq

end Candidate
