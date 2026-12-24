import Telescope

/-! The fourth moment needed in 538 is the squared Frobenius norm
of the Gram matrix. The energy lost at a history is a trace pairing. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate

variable {Q A H : Type} [Fintype Q] [Fintype A] [Fintype H]

def gramRows (M : Q × A → ℂ) (p : Q × Q) :=
  ∑ a, conj (M (p.2,a)) * M (p.1,a)

def onLetters (D : Q × Q → ℂ) (M : Q × A → ℂ) (p : Q × A) :=
  ∑ j, D (p.1,j) * M (j,p.2)

theorem trace_pair (D : Q × Q → ℂ) (M : Q × A → ℂ) :
    cross (onLetters D M) M = cross D (gramRows M) := by
  simp only [cross,gramRows,onLetters,Fintype.sum_prod_type,map_sum,map_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- D is the matrix of the rejected projector. The bound required
on D is its squared Frobenius norm, equal to rank for a projector. -/
theorem trace_bound (P : Reject (Q × A)) (D : Q × Q → ℂ) (M : Q × A → ℂ)
    (action : P.cut = onLetters D) :
    mass (P.cut M)^2 ≤ mass D * mass (gramRows M) := by
  have E : cross D (gramRows M) = (mass (P.cut M) : ℂ) := by
    rw [← trace_pair,← action, ← cross_self]
    have h := P.orth M M
    have d : cross (P.cut M) (M - P.cut M) =
        cross (P.cut M) M - cross (P.cut M) (P.cut M) := by
      simp only [cross,Pi.sub_apply,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mp (d.symm.trans h)
  have hc := cross_sq D (gramRows M)
  rw [E,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nn _)] at hc
  exact hc

/-- The state stores the square root of the probability times the
flattening in each block. This lets adaptive histories have zero weight. -/
theorem history_budget (P : H → Reject (Q × A)) (D : H → Q × Q → ℂ)
    (M : H → Q × A → ℂ) (w : H → ℝ)
    (hw : ∑ h, w h ^ 2 = 1)
    (action : ∀ h, (P h).cut = onLetters (D h))
    {R B : ℝ} (hR : 0 ≤ R) (size : ∀ h, mass (D h) ≤ R)
    (moment : ∑ h, w h ^ 2 * mass (gramRows (M h)) ≤ B) :
    mass ((Reject.history P).cut (fun p => (w p.1 : ℂ) • M p.1 p.2)) ^ 2 ≤ R * B := by
  have hs (h : H) :
      (P h).cut (fun a => (w h : ℂ) • M h a) = (w h : ℂ) • (P h).cut (M h) := by
    rw [action h]
    funext p
    simp only [onLetters,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [mass_prod]
  change (∑ h, mass ((P h).cut (fun a => (w h : ℂ) • M h a))) ^ 2 ≤ R * B
  simp_rw [hs, mass_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have C := sum_mul_sq_le_sq_mul_sq univ w (fun h => w h * mass ((P h).cut (M h)))
  rw [hw,one_mul] at C
  simp only [← mul_assoc,← pow_two] at C
  refine C.trans (le_trans ?_ (mul_le_mul_of_nonneg_left moment hR))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_pow,mul_left_comm R]
  exact mul_le_mul_of_nonneg_left ((trace_bound _ _ _ (action i)).trans
    (mul_le_mul_of_nonneg_right (size i) (mass_nn _))) (sq_nonneg _)

end Candidate
