import Agreement.Incidence
import Agreement.Rows
namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F : Type} [Field F] {n r : ℕ}

abbrev Rect (F : Type) (n r : ℕ) := Matrix (Fin n) (Fin r) F

theorem full_injection (A : Rect F n r) (ha : r ≤ A.rank) :
    Function.Injective (Matrix.toLin' A) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  have he := (Matrix.toLin' A).finrank_range_add_finrank_ker
  change A.rank + _ = finrank F (Col F r) at he
  rw [dimCol] at he
  omega

theorem retraction (A : Rect F n r) (ha : Function.Injective (Matrix.toLin' A)) :
    ∃ B : Rect F r n, B*A = 1 := by
  obtain ⟨L,hL⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  refine ⟨Matrix.toLin'.symm L,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul,LinearEquiv.apply_symm_apply,hL,Matrix.toLin'_one]

theorem factors (Z : Mat F n) (hr : Z.rank = r) :
    ∃ A B : Rect F n r, Function.Injective (Matrix.toLin' A) ∧
      Function.Injective (Matrix.toLin' B) ∧ Z = A*Bᵀ := by
  subst r
  let L := Matrix.toLin' Z
  let R := LinearMap.range L
  let e : R ≃ₗ[F] Col F Z.rank := (finBasis F R).equivFun
  let A : Rect F n Z.rank := Matrix.toLin'.symm (R.subtype.comp e.symm.toLinearMap)
  let B : Rect F Z.rank n := Matrix.toLin'.symm (e.toLinearMap.comp L.rangeRestrict)
  have he : Z = A*B := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    unfold A B
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    change L x = (e.symm (e (L.rangeRestrict x))).val
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨A,Bᵀ,full_injection _ ?_,full_injection _ ?_,by rw [Matrix.transpose_transpose]; exact he⟩
  · exact (congrArg Matrix.rank he).le.trans (Matrix.rank_mul_le_left _ _)
  · rw [Matrix.rank_transpose]
    exact (congrArg Matrix.rank he).le.trans (Matrix.rank_mul_le_right _ _)

theorem rank_positive {Z : Mat F n} (hz : Z ≠ 0) : 0 < Z.rank := by
  by_contra! h
  have he : LinearMap.range (Matrix.toLin' Z) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  apply hz
  apply Matrix.toLin'.injective
  rw [LinearMap.range_eq_bot.mp he,map_zero]

theorem mul_frame_inj (B : Rect F n r) (hi : Function.Injective (Matrix.toLin' B)) :
    Function.Injective (fun A : Rect F n r => A*Bᵀ) := by
  obtain ⟨R,hR⟩ := retraction B hi
  intro X Y he
  have h := congrArg (fun M => M*Rᵀ) he
  simpa only [Matrix.mul_assoc,← Matrix.transpose_mul,hR,Matrix.transpose_one,Matrix.mul_one] using h

theorem rows_of_mul (W : Submodule F (Mat F n)) (A B : Rect F n r) (h : A*Bᵀ ∈ W) :
    A*Bᵀ ∈ rowSlice W (Matrix.toLin' B) := by
  refine ⟨h,fun i => ⟨A i,?_⟩⟩
  funext j
  simp only [Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply]
  exact sum_congr rfl fun k _ => mul_comm _ _

variable [Fintype F]

theorem rect_card (F : Type) [Field F] [Fintype F] (n r : ℕ) :
    Fintype.card (Rect F n r) = Fintype.card F ^ (r*n) := by
  have he : Rect F n r ≃ₗ[F] Arrows F r n := Matrix.toLin'
  rw [Module.card_eq_pow_finrank (K:=F),he.finrank_eq,finrank_linearMap,dimCol,dimCol]

theorem rank_count (F : Type) [Field F] [Fintype F] (n r : ℕ) :
    #{Z : Mat F n | Z.rank = r} ≤ Fintype.card F ^ (2*r*n) := by
  let f (z : Rect F n r × Rect F n r) := z.1*z.2ᵀ
  have hh : univ.filter (fun Z : Mat F n => Z.rank = r) ⊆ univ.image f := by
    intro Z h
    obtain ⟨A,B,_,_,he⟩ := factors Z (mem_filter.mp h).2
    exact mem_image.mpr ⟨(A,B),mem_univ _,he.symm⟩
  refine (card_le_card hh).trans (card_image_le.trans ?_)
  rw [card_univ,Fintype.card_prod,rect_card,← pow_add,show 2*r*n = r*n+r*n by ring]
end
end Agreement
