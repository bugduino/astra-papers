import Agreement.KernelCount
namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F : Type} [Field F] {n : ℕ}

def pairing (F : Type) [Field F] (n : ℕ) :
    Mat F n →ₗ[F] Module.Dual F (Mat F n) where
  toFun Z :=
    { toFun := fun X => Matrix.trace (X * Z)
      map_add' := by intros; rw [add_mul,Matrix.trace_add]
      map_smul' := by intros; rw [smul_mul_assoc,Matrix.trace_smul]; rfl }
  map_add' := by
    intro Z Y
    apply LinearMap.ext
    intro X
    change Matrix.trace (X * (Z+Y)) = Matrix.trace (X*Z) + Matrix.trace (X*Y)
    rw [mul_add,Matrix.trace_add]
  map_smul' := by
    intro c Z
    apply LinearMap.ext
    intro X
    change Matrix.trace (X * (c • Z)) = c • Matrix.trace (X*Z)
    rw [mul_smul_comm,Matrix.trace_smul]

theorem pairing_injective (F : Type) [Field F] (n : ℕ) : Function.Injective (pairing F n) := by
  intro X Y h
  ext i j
  let E : Mat F n := Matrix.of (fun a b => if j = a then (if i = b then 1 else 0) else 0)
  have he (Z : Mat F n) : pairing F n Z E = Z i j := by
    change Matrix.trace (E * Z) = Z i j
    simp [Matrix.trace, Matrix.diag, E, Matrix.mul_apply,ite_mul]
  rw [← he X,h,he Y]

def traceDual (F : Type) [Field F] (n : ℕ) : Mat F n ≃ₗ[F] Module.Dual F (Mat F n) :=
  LinearEquiv.ofBijective (pairing F n)
    ⟨pairing_injective F n, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp)).mp (pairing_injective F n)⟩

@[simp] theorem traceDual_apply (Z X : Mat F n) :
    traceDual F n Z X = Matrix.trace (X*Z) := rfl

def orth (U : Submodule F (Mat F n)) : Submodule F (Mat F n) :=
  U.dualAnnihilator.map (traceDual F n).symm.toLinearMap

theorem mem_orth (U : Submodule F (Mat F n)) (Z : Mat F n) :
    Z ∈ orth U ↔ ∀ X ∈ U, Matrix.trace (X*Z) = 0 := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    intro x hx
    rw [← traceDual_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact (U.mem_dualAnnihilator f).mp hf x hx
  · intro h
    exact ⟨traceDual F n Z,(U.mem_dualAnnihilator _).mpr h,(traceDual F n).symm_apply_apply _⟩

theorem dim_orth (U : Submodule F (Mat F n)) :
    finrank F U + finrank F (orth U) = n*n := by
  unfold orth
  rw [LinearEquiv.finrank_map_eq,Subspace.finrank_add_finrank_dualAnnihilator_eq,dimMat]

theorem top_of_orth (U : Submodule F (Mat F n)) (h : ∀ Z ∈ orth U, Z = 0) : U = ⊤ := by
  have he : orth U = ⊥ := eq_bot_iff.mpr h
  have hd := dim_orth U
  rw [he,finrank_bot,add_zero] at hd
  exact Submodule.eq_top_of_finrank_eq (hd.trans (dimMat F n).symm)
end
end Agreement
