import SparseDraw

/-! A family of local contractions with exact second moments. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate
variable {B Ω : Type} [Fintype B] [DecidableEq B] [Fintype Ω]

structure FlatProbe (B Ω : Type) [DecidableEq B] [Fintype Ω] where
  col : B → Ω → ℂ
  env : Ω → ℝ
  ortho : ∀ i j, cross (col i) (col j) = if i = j then 1 else 0
  flat : ∀ b ω, ‖col b ω‖ ≤ env ω
  unit : ∑ ω, env ω ^ 2 = 1

namespace FlatProbe
variable (P : FlatProbe B Ω)
def run := (Draw.columns P.col P.ortho).run

theorem energy (x : B → ℂ) : ∑ ω, ‖P.run x ω‖^2 = ∑ b, ‖x b‖^2 :=
  (Draw.columns P.col P.ortho).energy x

theorem extract (x : B → ℂ) (b : B) : ‖x b‖ ≤ ∑ ω, P.env ω * ‖P.run x ω‖ := by
  have E : cross (P.col b) (P.run x) = x b := by
    simp only [cross,run,Draw.columns,mul_sum]
    rw [sum_comm]
    have H (a : B) : ∑ i, conj (P.col b i) * (x a * P.col a i) =
        x a * cross (P.col b) (P.col a) := by
      rw [cross,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp [H,P.ortho]
  calc
    ‖x b‖ = ‖cross (P.col b) (P.run x)‖ := congrArg _ E.symm
    _ ≤ _ := (cross_le _ _).trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (P.flat b i) (norm_nonneg _))

def dense : Mask.Law := ⟨1,one_pos,le_rfl⟩

theorem dense_bound (i : Fin 5) : ‖Mask.draw dense i‖ ≤ 1 := by
  fin_cases i <;> simp [Mask.draw,Mask.Law.u,dense]

def allPhases (B : Type) [Fintype B] [DecidableEq B] : FlatProbe B (B → Fin 5) where
  col := Mask.column dense
  env ω := Real.sqrt (Mask.prob dense ω)
  ortho := Mask.orthogonal dense
  flat b ω := by
    simp only [Mask.column,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_conj]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (dense_bound (ω b))
  unit := by simp_rw [Real.sq_sqrt (Mask.prob_nn _ _)]; exact Mask.total dense

end FlatProbe
end Candidate
