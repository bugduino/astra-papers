import CutBits
import CutSum
noncomputable section
namespace Candidate.ATG
open Finset
open scoped Classical
open MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)] (H : AddSubgroup (∀ i, A i))


def score (u : I → ℝ) := greedy (entropy H) (order u) u

def rankBits (K : Type) [Field K] (a : ∀ i, A i) (u : I → ℝ) (t : ℝ) :=
  bits (flatten H K a (high u t)).rank

variable (K : Type) [Field K] (a : ∀ i, A i)

theorem finite_rank_integral (u : I → ℝ) :
    Integrable (rankBits H K a u) volume := by
  have E : rankBits H K a u =
      fun t => ∑ i, (inc (entropy H) (order u) i -
        inc (entropy H) (order (-u)) i) * step (u i) t := by
    funext t
    rw [rankBits,log_rank]
    exact cut_sum _ _ _ _ (empty H) (sorts u) (sorts (-u)) t
  rw [E]
  exact steps_integrable _ _

/-- The two projection orders may break ties independently. -/
theorem directed_cut (u : I → ℝ) (o p : I ↪ ℕ) (h : Descends o u) (k : Descends p (-u)) :
    (∫ t, rankBits H K a u t) =
      greedy (entropy H) o u + greedy (entropy H) p (-u) := by
  simp_rw [rankBits,log_rank]
  exact proj_order _ _ _ _ (empty H) h k

theorem paired_cut (u : I → ℝ) :
    (∫ t, rankBits H K a u t) = score H u + score H (-u) :=
  directed_cut H K a u _ _ (sorts u) (sorts (-u))

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (proj : Ω → I → ℝ)

/-- Only invariance under reversal and integrability are used here.
This identifies the two *numerical* formulas. It does not assert that
either side equals a spectral value. -/
theorem cut_average (c : ℝ) (e : Ω ≃ᵐ Ω)
    (hμ : MeasurePreserving e μ μ) (hr : ∀ w, proj (e w) = -proj w)
    (hi : Integrable (fun w => score H (proj w)) μ) :
    c / 2 * (∫ w, ∫ t, rankBits H K a (proj w) t ∂volume ∂μ) =
      c * ∫ w, score H (proj w) ∂μ := by
  simp_rw [paired_cut,← hr]
  have hi' : Integrable (fun w => score H (proj (e w))) μ := (hμ.integrable_comp hi.aestronglyMeasurable).mpr hi
  have E : (∫ w, score H (proj (e w)) ∂μ) = ∫ w, score H (proj w) ∂μ :=
    hμ.integral_comp' (fun w => score H (proj w))
  rw [integral_add hi hi',E]; ring
end Candidate.ATG
