import Center10
import RadialRows
namespace Astra.Moment
noncomputable section
open Classical Finset Real Module
open scoped RealInnerProductSpace
variable {E J L : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype L] [Nonempty L] {p d R : ℕ}

abbrev Vec (R : ℕ) := EuclideanSpace ℝ (Fin R)
def overlook (P : L → Op E) (x : Fin d → L) :=
  ∃ v : E, ‖v‖ = 1 ∧ ∑ l, ⟪P l v,v⟫ ≤ (Fintype.card L:ℝ)/4 ∧ ∀ j, P (x j) v = v

lemma net_tests (L : Type) [Fintype L] [Nonempty L] (hr : 0 < R)
    (large : 1024*p ≤ d) {j : ℕ} (hj : p = 2^j) :
    ∃ S : Finset (Finset (Fin d → L)), S.card ≤ 65^(Fintype.card L*(R*R)) ∧
      (∀ s ∈ S, 16^p * s.card ≤ R * Fintype.card (Fin d → L)) ∧
      ∀ P : L → Op (Vec R), (∀ l, P l ∈ Ball (Vec R)) →
        ∃ s ∈ S, ∀ x, overlook P x → x ∈ s := by
  letI : NeZero R := ⟨hr.ne'⟩
  have dim : finrank ℝ (Op (Vec R)) = R*R := by
    let e : (Vec R →ₗ[ℝ] Vec R) ≃ₗ[ℝ] Op (Vec R) := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq,finrank_linearMap]
    simp only [Vec,finrank_euclideanSpace,Fintype.card_fin]
  obtain ⟨D,hd,size,hD⟩ := Isotropy.net (Ball (Vec R)) (fun _ hx => hx.2)
  rw [dim] at size
  let events (q : L → D) := univ.filter (fails (d:=d) (delta fun l => (q l).val))
  refine ⟨univ.image events,card_image_le.trans ?_,?_,?_⟩
  · rw [card_univ,Fintype.card_fun,Fintype.card_coe,mul_comm (Fintype.card L),pow_mul]
    exact Nat.pow_le_pow_left size _
  · intro s hs
    obtain ⟨q,_,rfl⟩ := mem_image.mp hs
    let P (l) := (q l).val
    have bp (l) : P l ∈ Ball (Vec R) := hd (q l).property
    have hh := matrix_rate (delta P) (sym_delta P bp) (centered P) (bound_delta P bp)
      (EuclideanSpace.basisFun (Fin R) ℝ) large hj
    rw [Fintype.card_fin] at hh
    exact hh
  intro P norm
  choose Q hq hδ using fun l => hD (P l) (norm l)
  let q : L → D := fun l => ⟨Q l,hq l⟩
  refine ⟨_,mem_image_of_mem events (mem_univ q),?_⟩
  rintro x ⟨v,hv,lo,hi⟩
  exact mem_filter.mpr ⟨mem_univ _,detects hv P Q hδ lo x hi⟩

def proj (W : Submodule ℝ E) : Op E := W.subtypeL.comp W.orthogonalProjection
lemma proj_in (W : Submodule ℝ E) : proj W ∈ Ball E := by
  refine ⟨fun x y => W.inner_orthogonalProjection_left_eq_right _ _,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  exact (W.orthogonalProjection.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right W.orthogonalProjection_norm_le (norm_nonneg _))

lemma proj_sum (W : Submodule ℝ E) (v : E) :
    ⟪proj W v,v⟫ = ∑ j, ⟪((stdOrthonormalBasis ℝ W) j : E),v⟫^2 := by
  have h := squares (stdOrthonormalBasis ℝ W) (W.orthogonalProjection v)
  simp_rw [W.inner_orthogonalProjection_eq_of_mem_left] at h
  rw [h,← real_inner_self_eq_norm_sq,W.inner_orthogonalProjection_eq_of_mem_left]
  rfl

#print axioms net_tests
end
end Astra.Moment
