import MaskProductLaw
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen

noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  {I T K : Finset R} {S : R → Finset A} {r : ℕ} {n : ℝ} {C : HalfCode R A r}
  {V : Finset ↥C.words}

/-- The normalized estimate on the actual five-point draws. -/
theorem prefixRatio (f : Fibre I S T V) (dis : Disjoint T I)
    (lo : r ≤ T.card + I.card) (hi : T.card + K.card ≤ r)
    (ki : Disjoint K I) (kt : Disjoint K T)
    (p : Law) (inv : p.θ*n = 1) (level : ∏ i ∈ I, p.θ * (S i).card ≤ 1)
    {w j : ℕ} (hw : 0 < w) (kj : K.card ≤ j) :
    (∑ ω : R → A → Fin 5, allProb p ω *
        (survivors K V (cells ω) / n^(r-T.card-K.card))^w) ≤ ((w:ℝ)^j)^w := by
  have hn : 0 < n := pos_of_mul_pos_right (by rw [inv]; norm_num : 0 < p.θ*n) p.pos.le
  simp only [div_pow, ← mul_div_assoc]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (factorialMoment f dis lo hi ki kt p.pos inv level (cellLaw p K) w).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc : w.factorial^K.card ≤ (w^j)^w := by
    refine (Nat.pow_le_pow_left (Nat.factorial_le_pow w) K.card).trans ?_
    rw [← pow_mul, ← pow_mul, Nat.mul_comm j]
    exact Nat.pow_le_pow_right hw (Nat.mul_le_mul_left _ kj)
  exact_mod_cast hc

/-- Root-free L² estimate for the largest normalized count on a finite family.
It suffices that the envelope chooses a member at each outcome. -/
theorem prefixMaximum {Ω L : Type} [Fintype Ω] (μ : Ω → ℝ)
    (nonneg : ∀ ω, 0 ≤ μ ω) (total : ∑ ω, μ ω = 1)
    (labels : Finset L) (D : L → Ω → ℝ) (F : Ω → ℝ)
    (choice : ∀ ω, ∃ l ∈ labels, F ω = D l ω) (h j : ℕ)
    (bounds : ∀ l ∈ labels, (∑ ω, μ ω * D l ω^(2*h)) ≤ (((2*h:ℕ):ℝ)^j)^(2*h)) :
    (∑ ω, μ ω * F ω^2)^h ≤ labels.card * (((2*h:ℕ):ℝ)^j)^(2*h) := by
  have J := (convexOn_pow (𝕜 := ℝ) h).map_sum_le (p := fun ω => F ω^2)
    (fun ω _ => nonneg ω) total (fun ω _ => sq_nonneg (F ω))
  simp only [smul_eq_mul, ← pow_mul] at J
  apply J.trans
  calc
    _ ≤ ∑ ω, ∑ l ∈ labels, μ ω * D l ω^(2*h) := by
      apply sum_le_sum
      intro ω _
      obtain ⟨l,hl,e⟩ := choice ω
      rw [e]
      apply single_le_sum _ hl
      intro i _
      rw [pow_mul]
      exact mul_nonneg (nonneg ω) (pow_nonneg (sq_nonneg _) _)
    _ ≤ ∑ _l ∈ labels, (((2*h:ℕ):ℝ)^j)^(2*h) := by
      rw [sum_comm]
      exact sum_le_sum bounds
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Candidate.Mask
