import CoverAverage
namespace Astra.Moment
noncomputable section
open Classical Finset Real Module Isotropy Finite
open scoped RealInnerProductSpace
variable {I J L : Type} [Fintype L] [Nonempty L] [Fintype I] [Fintype J] {d R t h : ℕ}

set_option maxHeartbeats 600000 in
theorem wide_of_samples {W : Space I} (y : I → Fin d → L)
    (V : L → Submodule ℝ (Dual ℝ W)) (inc : ∀ i j, coord W i ∈ V (y i j))
    (far' : Apart W h) (dim : finrank ℝ W = R)
    (ht : 0 < t) (fit : t*R < h)
    (sample : ∀ P : L → Op (Vec R), (∀ l, P l ∈ Ball (Vec R)) →
      2*(univ.filter fun i => overlook P (y i)).card ≤ t*R) :
    Fintype.card L * R ≤ 32*∑ l, finrank ℝ (V l) := by
  obtain ⟨f,b,hf,hb⟩ := disjoint_bases far' dim fit
  let e : Dual ℝ W ≃ₗ[ℝ] Vec R := LinearEquiv.ofFinrankEq _ _
    (by rw [Subspace.dual_finrank_eq,dim,finrank_euclideanSpace,Fintype.card_fin])
  let a := fun i => (b i).map e
  haveI : NeZero t := ⟨ht.ne'⟩
  obtain ⟨T,inj,bound⟩ := radial a
  let lift := T.comp e.toLinearMap
  let x (z : Fin t × Fin R) := unit (T (a z.1 z.2))
  let A (l : L) := (V l).map lift
  let P (l : L) := proj (A l)
  have ex (i j) : x (i,j) = unit (lift (coord W (f i j))) := by
    simp [x,a,lift,hb]
  have ok (i j) : ‖x (i,j)‖ = 1 :=
    one_unit ((map_ne_zero_iff T inj).mpr ((a i).ne_zero j))
  have contains (i j k) : P (y (f i j) k) (x (i,j)) = x (i,j) := by
    change ((A (y (f i j) k)).orthogonalProjection (x (i,j)) : Vec R) = x (i,j)
    rw [Submodule.orthogonalProjection_eq_self_iff]
    rw [ex]
    exact Submodule.smul_mem _ _ ⟨_,inc (f i j) k,rfl⟩
  have sub : (Miss x A).image (Function.uncurry f) ⊆ univ.filter (fun i => overlook P (y i)) := by
    intro i hi
    obtain ⟨⟨j,k⟩,hjk,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,_,ok j k,(mem_filter.mp hjk).2,contains j k⟩
  have c := card_le_card sub
  rw [card_image_of_injective _ hf] at c
  have control (v : Vec R) (hv : ‖v‖ = 1) :
      ∑ i, ⟪v,x i⟫^2 ≤ 4*t := by
    rw [Fintype.sum_prod_type]; simpa [x] using bound v hv
  have lo := wide_average ht x A control
    ((Nat.mul_le_mul_left 2 c).trans (sample P fun i => proj_in _))
  exact lo.trans (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => Submodule.finrank_map_le _ _))

#print axioms wide_of_samples
end
end Astra.Moment
