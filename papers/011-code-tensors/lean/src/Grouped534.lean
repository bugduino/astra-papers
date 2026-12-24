import GroupedArray
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical
variable {R A B : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Nonempty A] {r n : ℕ}

def joint_box (r n : ℕ) (x : (R → A) × B → ℂ) (g W : ℝ) :=
  ∀ᶠ k : ℕ in atTop, ∀ z : (Fin k → Fin n → B) → ℂ,
    Box.Certified r (contractAux (auxTensor (auxTensor x n) k) z) (((penalty g W)⁻¹^n)^k)

omit [DecidableEq B] [Nonempty A] in
theorem grouped_cap {x : (R → A) × B → ℂ} {g W : ℝ}
    (H : joint_box r n x g W) :
    StationaryCap r (auxTensor x n) (((Fintype.card A : ℝ)^r / penalty g W)^n) := by
  have hp : 0 < penalty g W := Real.exp_pos _
  filter_upwards [H] with k hk
  intro z y
  have E := (hk z).cap (by positivity)
  have R (q : ℝ) : ((q^n)^k)^r = ((q^r)^n)^k := by
    simp only [← pow_mul]
    congr 1; ring
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,
    R,← mul_pow,← mul_pow,inv_mul_eq_div] at E
  exact E

theorem stationary534_of_box (size : Fintype.card R = 2*r) (hn : 0 < n)
    (hsize : Fintype.card R ≤ n) (v x : (R → A) × B → ℂ) {g W : ℝ}
    (hw : 0 < W) (hx : mass x = 1) (hu : unique_aux r v)
    (hf : bounded_marginal r v ((Fintype.card A : ℝ)^r)⁻¹)
    (ho : 0 < overlap v x ^ 2) (test : joint_box r n x g W) :
    g ≤ W * bits (1 / overlap v x ^ 2) := by
  have hp : 0 < penalty g W := Real.exp_pos _
  have q : 0 < (Fintype.card A : ℝ)^r := by positivity
  have E := grouped_array size hn hsize v x (inv_pos.mpr q).le (div_pos q hp).le hu hf
    (grouped_cap test)
  rw [hx,mul_one,← mul_div_assoc,inv_mul_cancel₀ q.ne'] at E
  exact (gap_iff hw one_pos ho).mpr E
end Candidate
