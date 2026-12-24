import GoodCap
noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical ComplexConjugate
variable {V A Q : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [Fintype Q] [DecidableEq Q] {n d : ℕ}

variable (p : Law)

omit [DecidableEq A] in
theorem weighted_cross (x y : sample Q n × A → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ ω, ‖cross (fun a => x (ω,a)) (fun a => y (ω,a))‖^2 ≤
      sampleProb p ω * (c * mass (fun a => y (ω,a)))) :
    ‖cross x y‖^2 ≤ c * mass y := by
  let f (ω : sample Q n) := cross (fun a => x (ω,a)) (fun a => y (ω,a))
  let g (ω : sample Q n) := c * mass (fun a => y (ω,a))
  have gn (ω) : 0 ≤ g ω := mul_nonneg hc (mass_nn _)
  have E (ω) : ‖f ω‖ ≤ Real.sqrt (sampleProb p ω) * Real.sqrt (g ω) := by
    rw [← Real.sqrt_mul (sampleProb_nn p _)]
    exact Real.le_sqrt_of_sq_le (bound ω)
  rw [cross_prod]
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ f).trans
    (sum_le_sum (s := univ) (fun ω _ => E ω))) 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp_rw [Real.sq_sqrt (sampleProb_nn _ _),Real.sq_sqrt (gn _)]
  rw [batch_unit,one_mul,mass_prod,mul_sum]

variable {L : Type} [Fintype L] [DecidableEq L] {t : ℕ}

theorem good_total (sz : Fintype.card L = 2*t)
    (a : V → L → Q) (b : V → labels Q n) (z : V → ℂ) (R : V → Finset V)
    (S : Finset V) (d : ℕ)
    (inc : ∀ i j, j ∈ S → share t a i j → j ∈ R i)
    {B : ℝ} (hb : 0 ≤ B)
    (small : ∀ ω i, i ∈ S → live ω (b i) → ‖kernel p ω (b i) * z i‖^2 ≤ B)
    (y : sample Q n × (L → Q) → ℂ) {v : ℝ} (hv : 0 ≤ v)
    (cap : ∀ ω, PartialCap t (fun i => y (ω,i)) (v * mass (fun i => y (ω,i)))) :
    ‖cross (goodPart p a b z R S d) y‖^2 ≤
      ((d:ℝ)+1)^2 * B * v * mass y := by
  apply weighted_cross p _ _ (by positivity)
  intro ω
  apply (good_cap p sz a b z R S d inc hb small ω _ (cap ω)).trans
  exact le_of_eq (by ring)
end Candidate.Mask
