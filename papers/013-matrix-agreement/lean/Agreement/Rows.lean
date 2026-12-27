import Agreement.KernelCount

/-! Dimension by revealing rows in order. -/
namespace Agreement
noncomputable section
open Finset Module
open scoped Classical

variable {F : Type} [Field F] {n r : ℕ}

def readRow (i : Fin n) : Mat F n →ₗ[F] Col F n where
  toFun Z := Z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prefixSpace (W : Submodule F (Mat F n)) (k : ℕ) : Submodule F (Mat F n) where
  carrier := {Z | Z ∈ W ∧ ∀ i : Fin n, i.val < k → Z i = 0}
  add_mem' := by
    intro x y hx hy
    refine ⟨W.add_mem hx.1 hy.1,fun i hi => ?_⟩
    change x i + y i = 0
    rw [hx.2 i hi,hy.2 i hi,add_zero]
  zero_mem' := ⟨W.zero_mem,fun _ _ => rfl⟩
  smul_mem' := by
    intro a x hx
    refine ⟨W.smul_mem a hx.1,fun i hi => ?_⟩
    change a • x i = 0
    rw [hx.2 i hi,smul_zero]

def rowSpace (W : Submodule F (Mat F n)) (i : Fin n) :=
  (prefixSpace W i.val).map (readRow i)

theorem row_step (W : Submodule F (Mat F n)) (i : Fin n) :
    finrank F (rowSpace W i) + finrank F (prefixSpace W (i.val+1)) =
      finrank F (prefixSpace W i.val) := by
  let U := prefixSpace W i.val
  let L := (readRow (F := F) i).domRestrict U
  have he : (LinearMap.ker L).map U.subtype = prefixSpace W (i.val+1) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z.property.1,fun j hj => ?_⟩
      by_cases ji : j = i
      · subst j
        exact hz
      · exact z.property.2 j (by have := mt (@Fin.ext n j i) ji; omega)
    · intro hx
      exact ⟨⟨x,hx.1,fun j hj => hx.2 j (by omega)⟩, hx.2 i (by omega),rfl⟩
  have h := L.finrank_range_add_finrank_ker
  rw [← he,Submodule.finrank_map_subtype_eq]
  unfold L at h
  rw [LinearMap.range_domRestrict] at h
  exact h

theorem row_total (W : Submodule F (Mat F n)) :
    ∑ i : Fin n, finrank F (rowSpace W i) = finrank F W := by
  have he (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ univ.filter (fun i : Fin n => i.val < k), finrank F (rowSpace W i)) +
        finrank F (prefixSpace W k) = finrank F W := by
    induction k with
    | zero =>
      have hz : prefixSpace W 0 = W := by
        ext x
        exact ⟨fun h => h.1,fun h => ⟨h,by simp⟩⟩
      rw [hz]
      simp
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      have hh : univ.filter (fun j : Fin n => j.val < k+1) =
          insert i (univ.filter (fun j : Fin n => j.val < k)) := by
        ext j
        simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,i]
        omega
      rw [hh,sum_insert (by simp [i]),add_comm (finrank F (rowSpace W i)),add_assoc,
        show finrank F (rowSpace W i) + finrank F (prefixSpace W (k+1)) =
          finrank F (prefixSpace W k) from row_step W i]
      exact ih (by omega)
  have hz : prefixSpace W n = ⊥ := by
    apply eq_bot_iff.mpr
    intro Z hZ
    change Z = 0
    ext i j
    exact congrFun (hZ.2 i i.isLt) j
  have hf : univ.filter (fun i : Fin n => i.val < n) = univ := filter_true_of_mem fun i _ => i.isLt
  have h := he n le_rfl
  rw [hf,hz,finrank_bot,add_zero] at h
  exact h

def rowSlice (W : Submodule F (Mat F n)) (C : Col F r →ₗ[F] Col F n) :
    Submodule F (Mat F n) where
  carrier := {Z | Z ∈ W ∧ ∀ i, Z i ∈ LinearMap.range C}
  add_mem' hx hy := ⟨W.add_mem hx.1 hy.1,fun i => (LinearMap.range C).add_mem (hx.2 i) (hy.2 i)⟩
  zero_mem' := ⟨W.zero_mem,fun _ => (LinearMap.range C).zero_mem⟩
  smul_mem' a _ hx := ⟨W.smul_mem a hx.1,fun i => (LinearMap.range C).smul_mem a (hx.2 i)⟩

theorem slice_bound (W : Submodule F (Mat F n)) (C : Col F r →ₗ[F] Col F n) :
    finrank F (rowSlice W C) ≤ ∑ i : Fin n, finrank F ((rowSpace W i).comap C) := by
  rw [← row_total]
  refine sum_le_sum fun i _ => ?_
  have h : rowSpace (rowSlice W C) i ≤ ((rowSpace W i).comap C).map C := by
    rintro x ⟨Z,hZ,rfl⟩
    obtain ⟨v,hv⟩ := hZ.1.2 i
    refine ⟨v,?_,hv⟩
    exact ⟨Z,⟨hZ.1.1,hZ.2⟩,hv.symm⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
end
end Agreement
