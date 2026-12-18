import Fold
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Data.Matrix.Rank
namespace Astra
noncomputable section
open Classical Finset Module Submodule Polynomial Matrix
variable {K : Type} [Field K] {k : ℕ}

lemma basis_within (U : Submodule K (Fin k → K)) :
    ∃ (b : Basis (Fin k) K (Fin k → K)) (s : Finset (Fin k)),
      finrank K U ≤ s.card ∧ ∀ i ∈ s, b i ∈ U := by
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (le_refl (finrank K U))
  let w := U.subtype ∘ v
  have hw : LinearIndependent K w := hv.map' _ (ker_subtype U)
  let A := hw.linearIndepOn_id.extend (Set.subset_univ (Set.range w))
  let B : Basis A K (Fin k → K) := Basis.extend hw.linearIndepOn_id
  letI : Fintype A := Fintype.ofFinite A
  have hc : Fintype.card A = Fintype.card (Fin k) :=
    (finrank_eq_card_basis B).symm.trans (finrank_pi K)
  let e := Fintype.equivOfCardEq hc
  let b := B.reindex e
  have hin : Set.range w ⊆ A := hw.linearIndepOn_id.subset_extend _
  let f : Fin (finrank K U) → Fin k := fun i => e ⟨w i,hin (Set.mem_range_self i)⟩
  have hfb (i) : b (f i) = w i := by
    unfold b f
    rw [Basis.reindex_apply,Equiv.symm_apply_apply]
    exact Basis.extend_apply_self hw.linearIndepOn_id _
  have hi : Function.Injective f := by
    intro i j hh
    exact hw.injective (by rw [← hfb i,← hfb j,hh])
  refine ⟨b,univ.image f,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin],?_⟩
  intro i hi'
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
  rw [hfb]
  exact (v j).property

lemma column_dvd (B : Matrix (Fin k) (Fin k) K[X]) (s : Finset (Fin k))
    (p : K[X]) (h : ∀ i ∈ s, ∀ j, p ∣ B j i) :
    p^s.card ∣ B.det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have hh := prod_dvd_prod_of_dvd (s:=s) (fun _ => p) (fun i => B (σ i) i)
    (fun i hi => h i hi _)
  rw [prod_const] at hh
  exact hh.trans (prod_dvd_prod_of_subset s univ (fun i => B (σ i) i) (subset_univ s))

lemma root_rank (A : Matrix (Fin k) (Fin k) K[X]) (hn : A.det ≠ 0) (a : K) :
    k ≤ (A.map (evalRingHom a)).rank + A.det.rootMultiplicity a := by
  let M := A.map (evalRingHom a)
  let U := LinearMap.ker M.mulVecLin
  obtain ⟨b,s,hcard,hb⟩ := basis_within U
  let N := (Pi.basisFun K (Fin k)).toMatrix b
  have nd : N.det ≠ 0 := by
    have nd' := (Pi.basisFun K (Fin k)).isUnit_det b
    rw [Basis.det_apply] at nd'
    exact nd'.ne_zero
  have ent (i j) : N j i = b i j := by simp [N,Basis.toMatrix_apply,Pi.basisFun_repr]
  have hd : (X - C a)^s.card ∣ (A * N.map C).det := by
    apply column_dvd
    intro i hi j
    rw [dvd_iff_isRoot]
    change eval a ((A * N.map C) j i) = 0
    have h0 : M.mulVecLin (b i) = 0 := hb i hi
    have hz := congrFun h0 j
    simp only [Matrix.mul_apply,Matrix.map_apply,eval_finset_sum,eval_mul,eval_C,ent]
    exact hz
  have hh : (A * N.map C).det = A.det * C N.det := by
    rw [Matrix.det_mul,C.map_det]
    rfl
  rw [hh] at hd
  have hu : IsUnit (C N.det) := (isUnit_iff_ne_zero.mpr nd).map C
  have hm := (Polynomial.le_rootMultiplicity_iff hn).mpr ((hu.dvd_mul_right).mp hd)
  have he : M.rank + finrank K U = k := by
    simpa [U,Matrix.rank,finrank_pi] using M.mulVecLin.finrank_range_add_finrank_ker
  change k ≤ M.rank + _
  omega

#print axioms root_rank
end
end Astra
