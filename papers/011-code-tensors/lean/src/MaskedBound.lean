import GoodTotal
noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical ComplexConjugate
variable {V L Q : Type} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
  [Fintype Q] [DecidableEq Q] {n t d : ℕ}

theorem sq_add_le {x y : ℂ} {a b : ℝ} (hx : ‖x‖^2 ≤ a) (hy : ‖y‖^2 ≤ b) :
    ‖x+y‖^2 ≤ 2*(a+b) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

variable (p : Law)
theorem masked_bound (sz : Fintype.card L = 2*t)
    (a : V → L → Q) (b : V → labels Q n) (z : V → ℂ) (R : V → Finset V)
    (S : Finset V) (hd : 0 < d)
    (supp : ∀ i, i ∉ S → z i = 0)
    (inj : ∀ i j, a i = a j → b i = b j → i=j)
    (inc : ∀ i j, j ∈ S → share t a i j → j ∈ R i)
    {K : ℝ} (bound : ∀ i, ∑ j ∈ R i, p.θ^(diffAt (b i) (b j)).card ≤ K)
    {B : ℝ} (hb : 0 ≤ B)
    (small : ∀ ω i, i ∈ S → live ω (b i) → ‖kernel p ω (b i) * z i‖^2 ≤ B)
    (y : sample Q n × (L → Q) → ℂ) {v : ℝ} (hv : 0 ≤ v)
    (cap : ∀ ω, PartialCap t (fun i => y (ω,i)) (v * mass (fun i => y (ω,i)))) :
    ‖cross (whole p a b z) y‖^2 ≤
      2 * (((d:ℝ)+1)^2 * B * v + K * mass z / d) * mass y := by
  have E := bad_energy p (d := d) a b z R inj bound
  rw [mul_comm,← le_div_iff₀ (show (0:ℝ) < d by positivity)] at E
  have F := (cross_sq (badPart p a b z R d) y).trans
    (mul_le_mul_of_nonneg_right E (mass_nn _))
  rw [split_good p a b z R S d supp,cross_sum_left,mul_assoc (2:ℝ),add_mul]
  exact sq_add_le (good_total p sz a b z R S d inc hb small y hv cap) F
end Candidate.Mask
