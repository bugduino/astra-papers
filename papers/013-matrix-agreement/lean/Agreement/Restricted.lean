import Agreement.Assembly
import Agreement.Symmetry

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F Y : Type} [Field F] [Fintype F] [AddCommGroup Y] [Module F Y] {n w : ℕ}

theorem penalty_bounds (s d w a t : ℝ) (sd : 0 < s) (s1 : s ≤ 1) (dd : 0 < d)
    (w0 : 0 ≤ w) (a1 : 1 ≤ a) (budget : a ≤ s^2*d/1024)
    (wd : s*d/4 ≤ w)
    (ht : 128*(d+w)/(s*d) * (t - 2*a) ≤ d+w) :
    t ≤ s*d/100 ∧ w+d*(128*(d+w)/(s*d)*a) ≤ 641*a*w/s^2 := by
  let c := 128*(d+w)/(s*d)
  have hc : 0 < c := by unfold c; positivity
  have he : c*(s*d/128) = d+w := by unfold c; field_simp
  have hl : t - 2*a ≤ s*d/128 := le_of_mul_le_mul_left (ht.trans_eq he.symm) hc
  refine ⟨by linarith only [hl,data_loss a d s dd.le sd.le s1 budget],?_⟩
  have hb : (d*(c*a))*s = 128*a*(d+w) := by unfold c; field_simp; ring
  have h := (count_products s a w d _ 0 sd s1 a1 w0 (by linarith) hb le_rfl (by norm_num)).1
  apply (le_div_iff₀' (by positivity : 0 < s^2)).mpr
  exact h

/-- Exact restricted bilinear scheme of Section 3, with no hypothesis about
ranks of residuals or the existence of good spaces. -/
theorem restricted (P : Predictor F Y n w) (π : Mat F n →ₗ[F] Y)
    (p q : Law (Mat F n)) {s ρ : ℝ}
    (sg : 0 < s) (s1 : s ≤ 1) (n0 : 0 < (n:ℝ))
    (hp : 0 < ρ) (win : ρ ≤ p.success q (P.hit π))
    (budget : cost F ρ ≤ s^2*(n:ℝ)^2/1024)
    (wd : s*(n:ℝ)^2/4 ≤ (w:ℝ)) :
    ∃ (D S : Submodule F (Mat F n)),
      entropy p * (n:ℝ)^2 - cost F ρ ≤ finrank F D ∧
      (entropy q - s/100)*(n:ℝ)^2 ≤ finrank F S ∧
      Scheme D S (fun A X => π (A*X)) (641*cost F ρ*w/s^2) := by
  let d := (n:ℝ)^2
  let c := 128*(d+w)/(s*d)
  have dc : 0 < d := by unfold d; positivity
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,T,G,ht,hg,hl,hr⟩ := weighted_selection F Y p q (P.hit π) P.graph hp win hc
  have hdim : (finrank F (LiftSpace F n w):ℝ) = d+w := by
    simp [LiftSpace,finrank_prod, d, sq]
  rw [hdim] at hl
  have ca : 1 ≤ cost F ρ := le_max_left _ _
  obtain ⟨lossT,price⟩ := penalty_bounds s d w (cost F ρ) (loss F q T) sg s1 dc
    (by positivity) ca budget wd hl
  refine ⟨Predictor.leftSpace G B,P.rightSpace T,?_,?_,?_⟩
  · have m := affine_lower p _ (entropy_cap p n0) (lt_of_lt_of_le (by positivity) hg)
      (Predictor.left_diff G B)
    linarith only [m,loss_le F p ((cost_bound F hp).trans hg)]
  · have m := affine_lower q _ (entropy_cap q n0) ht (P.right_diff T)
    unfold d at lossT
    linarith only [m,lossT]
  · have h : 0 ≤ c * cost F ρ := mul_nonneg hc.le (by linarith)
    refine (P.assemble π G T B _ h ?_).mono ?_
    · intro A hA
      exact hr A hA (P.err π A B) (P.left A - P.left B) (P.err_fiber π A B)
    · rw [← sq]
      exact price

/-- Both the dimension and product estimates in Section 3 for all the
inputs in Theorem 2.1, with the original projection. -/
theorem section_three [FiniteDimensional F Y]
    (P : Predictor F Y n w) (π : Mat F n →ₗ[F] Y)
    (sur : Function.Surjective π) (p q : Law (Mat F n)) {s ρ : ℝ}
    (frac : Fractions s (entropy p) (entropy q) (finrank F Y / (n:ℝ)^2))
    (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ))
    (hp : 0 < ρ) (win : ρ ≤ p.success q (P.hit π))
    (budget : cost F ρ ≤ s^2*(n:ℝ)^2/1024) :
    s*(n:ℝ)^2/4 ≤ (w:ℝ) ∧
    ∃ (D S : Submodule F (Mat F n)),
      entropy p * (n:ℝ)^2 - cost F ρ ≤ finrank F D ∧
      (entropy q - s/100)*(n:ℝ)^2 ≤ finrank F S ∧
      Scheme D S (fun A X => π (A*X)) (641*cost F ρ*w/s^2) := by
  have wd := width P π sur p q frac sg s1 hn hp win budget
  exact ⟨wd,restricted P π p q sg s1 (lt_of_lt_of_le (by positivity) hn) hp win budget wd⟩
end
end Agreement
