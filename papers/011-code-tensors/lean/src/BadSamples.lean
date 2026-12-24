import MaskedSigns
noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical ComplexConjugate
variable {V A Q : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [Fintype Q] [DecidableEq Q] {n d : ℕ}

def crowd (b : V → labels Q n) (R : V → Finset V) (i : V) (ω : sample Q n) :=
  (R i).filter (fun j => live ω (b j))

def crowded (b : V → labels Q n) (R : V → Finset V) (d : ℕ) (i : V) (ω : sample Q n) :=
  d < (crowd b R i ω).card

omit [Fintype V] [DecidableEq V] [Fintype Q] in
theorem crowded_mask (b : V → labels Q n) (R : V → Finset V) (d : ℕ) (i : V) :
    ByMask (crowded b R d i) := by
  intro j a ω
  simp only [crowded,crowd,flip_live]

variable (p : Law)
omit [Fintype V] [DecidableEq V] in
theorem crowded_estimate (b : V → labels Q n) (R : V → Finset V) (i : V)
    {K : ℝ} (H : ∑ j ∈ R i, p.θ^(diffAt (b i) (b j)).card ≤ K) :
    (d:ℝ) * (∑ ω, sampleProb p ω * ‖kernel p ω (b i)‖^2 *
       (if crowded b R d i ω then 1 else 0)) ≤ K := by
  let f (ω) := sampleProb p ω * ‖kernel p ω (b i)‖^2
  have E (ω : sample Q n) :
      (d:ℝ) * (f ω * (if crowded b R d i ω then 1 else 0)) ≤
      ∑ j ∈ R i, f ω * (if live ω (b j) then 1 else 0) := by
    have fn : 0 ≤ f ω := mul_nonneg (sampleProb_nn _ _) (sq_nonneg _)
    rw [← mul_sum,sum_boole,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ fn
    split
    · rename_i h
      rw [mul_one]
      exact Nat.cast_le.mpr (le_of_lt h)
    · rw [mul_zero]; positivity
  have B := sum_le_sum (s := univ) (fun ω _ => E ω)
  rw [← mul_sum,sum_comm (s := univ) (t := R i)] at B
  simp only [f,pair_survival] at B
  exact B.trans H

def badPart (a : V → A) (b : V → labels Q n) (z : V → ℂ) (R : V → Finset V)
    (d : ℕ) (u : sample Q n × A) :=
  ∑ i, columnAt p (a i) (b i) (z i) (crowded b R d i) u

omit [DecidableEq V] in
theorem bad_energy (a : V → A) (b : V → labels Q n) (z : V → ℂ) (R : V → Finset V)
    (inj : ∀ i j, a i = a j → b i = b j → i=j)
    {K : ℝ} (H : ∀ i, ∑ j ∈ R i, p.θ^(diffAt (b i) (b j)).card ≤ K) :
    (d:ℝ) * mass (badPart p a b z R d) ≤ K * mass z := by
  conv_rhs => rw [mass]
  unfold badPart
  rw [mass_orth _ (fun i j ne =>
    column_orth p _ _ _ _ _ _ (crowded_mask _ _ _ _) (crowded_mask _ _ _ _)
      (fun he eq => ne (inj i j he eq))),mul_sum,mul_sum]
  apply sum_le_sum
  intro i _
  rw [column_mass,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (crowded_estimate p b R i (H i)) (sq_nonneg _)

end Candidate.Mask
