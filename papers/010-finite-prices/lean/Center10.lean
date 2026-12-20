import OperatorTest
import OperatorNet
namespace Astra.Moment
noncomputable section
open Classical Finset Real
open scoped RealInnerProductSpace
variable {E J L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype J]
    [Fintype L] [Nonempty L] {p d : ℕ}

def mean (P : L → Op E) := (Fintype.card L:ℝ)⁻¹ • ∑ l, P l
def delta (P : L → Op E) (l : L) := P l - mean P
def Ball (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {T : Op E | Sym T ∧ ‖T‖ ≤ 1}

lemma centered (P : L → Op E) : ∑ l, delta P l = 0 := by
  simp only [delta,mean,sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul,mul_inv_cancel₀ (by positivity),one_smul,sub_self]

lemma sym_delta (P : L → Op E) (bp : ∀ l, P l ∈ Ball E) (l : L) : Sym (delta P l) := by
  intro x y
  have he (j) : ⟪P j x,y⟫ = ⟪x,P j y⟫ := (bp j).1 x y
  simp only [delta,mean,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,sum_inner,inner_sum,he]

lemma bound_delta (P : L → Op E) (bp : ∀ l, P l ∈ Ball E) (l : L) : ‖delta P l‖ ≤ 2 := by
  have hh : ‖∑ j, P j‖ ≤ (Fintype.card L:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using sum_le_sum (s:=univ) (f:=fun i => ‖P i‖) (g:=fun _ => (1:ℝ)) fun i _ => (bp i).2
  have e : ‖mean P‖ ≤ 1 := by
    rw [mean,norm_smul ((Fintype.card L:ℝ)⁻¹) (∑ l, P l),Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
    exact hh
  exact (norm_sub_le _ _).trans (by linarith [(bp l).2])

lemma stay {v : E} (hv : ‖v‖ = 1) {P Q : Op E} (close : dist P Q ≤ 1/32) :
    ⟪P v,v⟫ - 1/32 ≤ ⟪Q v,v⟫ ∧ ⟪Q v,v⟫ ≤ ⟪P v,v⟫ + 1/32 := by
  rw [dist_eq_norm] at close
  have ht := abs_real_inner_le_norm ((P-Q) v) v
  have hp := (P-Q).le_opNorm v
  rw [hv,mul_one] at hp
  rw [hv,mul_one,ContinuousLinearMap.sub_apply,inner_sub_left] at ht
  rw [ContinuousLinearMap.sub_apply] at hp
  exact ⟨by linarith [(abs_le.mp ht).2],by linarith [(abs_le.mp ht).1]⟩

lemma detects {v : E} (hv : ‖v‖ = 1) (P Q : L → Op E) (hh : ∀ l, dist (P l) (Q l) ≤ 1/32)
    (low : ∑ l, ⟪P l v,v⟫ ≤ (Fintype.card L:ℝ)/4)
    (x : Fin d → L) (full : ∀ i, P (x i) v = v) : fails (delta Q) x := by
  have bound : ⟪mean Q v,v⟫ ≤ 1/4 + 1/32 := by
    simp only [mean,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
      real_inner_smul_left,sum_inner]
    rw [inv_mul_le_iff₀ (by positivity)]
    have he := sum_le_sum (s:=univ) fun i _ => (stay hv (hh i)).2
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at he
    linarith
  refine ⟨v,hv,?_⟩
  have each (i) (_ : i ∈ (univ : Finset (Fin d))) : 1/2 ≤ ⟪delta Q (x i) v,v⟫ := by
    have e := (stay hv (hh (x i))).1
    rw [full,real_inner_self_eq_norm_sq,hv] at e
    rw [delta,ContinuousLinearMap.sub_apply,inner_sub_left]
    linarith
  rw [ContinuousLinearMap.sum_apply,sum_inner]
  have lt := sum_le_sum each
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lt
  linarith
end
end Astra.Moment
