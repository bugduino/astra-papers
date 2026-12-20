import FrameVolume

namespace Astra.Isotropy
noncomputable section
open Classical Finset Real
open scoped RealInnerProductSpace
variable {E J B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype J] [DecidableEq J] [Fintype B]

def scores (b : B → Basis J ℝ E) (T : E →ₗ[ℝ] E) := ∑ i, weight (b i) T

lemma radial [Nonempty B] (b : B → Basis J ℝ E) :
    ∃ T : E →ₗ[ℝ] E, Function.Injective T ∧ ∀ v : E, ‖v‖ = 1 →
      ∑ i, ∑ j, ⟪v,unit (T (b i j))⟫^2 ≤ 4*Fintype.card B := by
  let S := scores b '' {T : E →ₗ[ℝ] E | Function.Injective T}
  have bound : BddAbove S := by
    choose c hc using fun i => cap (b i)
    refine ⟨∑ i, c i,?_⟩
    rintro _ ⟨T,ht,rfl⟩
    exact sum_le_sum fun i _ => hc i T ht
  have ne : S.Nonempty := ⟨_,LinearMap.id,fun _ _ h => h,rfl⟩
  have hp : (0:ℝ) < Fintype.card B := by positivity
  obtain ⟨_,⟨T,ht,rfl⟩,high⟩ := exists_lt_of_lt_csSup ne
    (sub_lt_self _ (show (0:ℝ) < Fintype.card B / 2 by positivity))
  refine ⟨T,ht,fun v hv => ?_⟩
  have good : Function.Injective ((axis v).comp T) := (ax_inj v hv).comp ht
  have up : scores b ((axis v).comp T) ≤ sSup S := le_csSup bound ⟨_,good,rfl⟩
  have rise := sum_le_sum (s:=univ) (fun i _ => improve (b i) ht v hv)
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum] at rise
  unfold scores at up high
  linarith only [up,high,rise]

#print axioms radial
end
end Astra.Isotropy
