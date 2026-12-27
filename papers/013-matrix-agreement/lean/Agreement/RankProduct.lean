import Agreement.BlockRule
import Agreement.Factors
import Mathlib.LinearAlgebra.Matrix.Reindex
namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F V : Type} [Field F] [Ring V] [Algebra F V] {n t : ℕ}

def applyForm (l : Mat F n →ₗ[F] F) : Mat V n →ₗ[F] V where
  toFun := liftForm l
  map_add' := by
    intro x y
    simp [liftForm,entry,smul_add,sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [liftForm,entry,Matrix.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _

def flattened (F : Type) [Field F] (n t : ℕ) :
    Mat (Mat F t) n ≃ₐ[F] Mat F (n*t) :=
  (Matrix.compAlgEquiv (Fin n) (Fin t) F F).trans (Matrix.reindexAlgEquiv _ _ finProdFinEquiv)

theorem submultiplicative (F : Type) [Field F] (n t : ℕ) :
    ordinaryRank F (n*t) ≤ ordinaryRank F n * ordinaryRank F t := by
  let e := flattened F n t
  obtain ⟨l,m,z,h⟩ := exact_at_rank F n
  obtain ⟨u,v,c,g⟩ := exact_at_rank F t
  let A (i : Fin (ordinaryRank F n)) := (applyForm (V:=Mat F t) (l i)).comp e.symm.toLinearEquiv.toLinearMap
  let B (i : Fin (ordinaryRank F n)) := (applyForm (V:=Mat F t) (m i)).comp e.symm.toLinearEquiv.toLinearMap
  let D := e.toLinearEquiv.toLinearMap.comp (blockDecoder z)
  have he (X Y : Mat F (n*t)) :
      X*Y = D (fun i => A i X * B i Y) := by
    change X*Y = e (blockDecoder z _)
    have E := congrArg e (lift_product l m z h (e.symm X) (e.symm Y))
    rw [map_mul,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply] at E
    exact E.symm
  let R (i : Fin (ordinaryRank F n)) :=
    D.comp (LinearMap.single F (fun _ : Fin (ordinaryRank F n) => Mat F t) i)
  have hS : Scheme (⊤ : Submodule F (Mat F (n*t))) ⊤ (fun X Y => X*Y)
      (((ordinaryRank F n * ordinaryRank F t:ℕ)):ℝ) := by
    refine ⟨Fin (ordinaryRank F n) × Fin (ordinaryRank F t),inferInstance,
      fun i => (u i.2).comp (A i.1), fun i => (v i.2).comp (B i.1),fun i => R i.1 (c i.2),
      by simp,?_⟩
    intro X _ Y _
    dsimp only
    rw [he X Y,list_readout D,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [g (A i X) (B i Y),map_sum]
    exact sum_congr rfl fun j _ => map_smul (R i) _ _
  exact_mod_cast rank_le hS

def pad (L : Rect F t n) (R : Rect F n t) : Mat F n →ₗ[F] Mat F t where
  toFun M := L*M*R
  map_add' := by intros; simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul];rfl

theorem monotone_rank (F : Type) [Field F] (h : n ≤ t) :
    ordinaryRank F n ≤ ordinaryRank F t := by
  let L : Rect F t n := (1 : Mat F t).submatrix id (Fin.castLE h)
  let R : Rect F n t := (1 : Mat F t).submatrix (Fin.castLE h) id
  have inv : R*L = 1 := by
    ext i j
    rw [Matrix.mul_apply,sum_eq_single (Fin.castLE h j)]
    · simp [R,L,Matrix.one_apply,Fin.ext_iff]
    · intro k _ hkj
      simp [L,Matrix.one_apply,hkj]
    · simp
  obtain ⟨l,m,z,e⟩ := exact_at_rank F t
  apply Nat.sInf_le (s:={w | exactCost F n w})
  refine ⟨fun i => (l i).comp (pad L R),fun i => (m i).comp (pad L R),
    fun i => pad R L (z i),?_⟩
  intro X Y
  have he : pad R L (pad L R X * pad L R Y) = X*Y := by
    change R*(L*X*R*(L*Y*R))*L = _
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc R L,inv,Matrix.one_mul,Matrix.mul_one]
  rw [← he,e,map_sum]
  exact sum_congr rfl fun i _ => map_smul (pad R L) _ _
end
end Agreement
