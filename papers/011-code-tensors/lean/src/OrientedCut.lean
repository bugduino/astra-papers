import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
noncomputable section
namespace Candidate.ATG
open Finset
open scoped Classical
open MeasureTheory

def step (x t : ℝ) : ℝ := (if t < x then 1 else 0) - (if t < 0 then 1 else 0)

theorem step_form (x : ℝ) :
    step x = (Set.Ico 0 x).indicator (fun _ => (1:ℝ)) -
      (Set.Ico x 0).indicator (fun _ => (1:ℝ)) := by
  funext t
  simp only [step,Pi.sub_apply,Set.indicator,Set.mem_Ico]
  by_cases a : t < x <;> by_cases b : t < 0 <;> simp [a,b,←not_lt]

theorem finite_strip (a b : ℝ) :
    Integrable ((Set.Ico a b).indicator (fun _ => (1:ℝ))) volume :=
  (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const.mpr (Or.inr measure_Ico_lt_top))

theorem strip_length (a b : ℝ) :
    (∫ t, (Set.Ico a b).indicator (fun _ => (1:ℝ)) t) = max (b-a) 0 := by
  rw [integral_indicator_const 1 measurableSet_Ico,Measure.real,Real.volume_Ico,
    ENNReal.toReal_ofReal',smul_eq_mul,mul_one]

theorem step_integrable (x : ℝ) : Integrable (step x) volume := by
  rw [step_form]
  exact (finite_strip 0 x).sub (finite_strip x 0)

theorem step_integral (x : ℝ) : (∫ t, step x t) = x := by
  simp only [step_form,Pi.sub_apply]
  rw [integral_sub (finite_strip 0 x) (finite_strip x 0),strip_length,strip_length]
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; linarith
  rw [max_eq_right (by linarith),max_eq_left (by linarith)]; linarith
end Candidate.ATG
