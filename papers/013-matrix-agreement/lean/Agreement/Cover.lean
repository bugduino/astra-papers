import Agreement.Moving
import Agreement.TracePair

namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F : Type} [Field F] {n j : ℕ}

def joinCopies (U : Submodule F (Mat F n)) (L R : Fin j → Mat F n) :
    (Fin j → U) →ₗ[F] Mat F n where
  toFun x := ∑ i, L i * (x i).val * R i
  map_add' := by
    intro x y
    simp only [Pi.add_apply,Submodule.coe_add,mul_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro a x
    simp only [Pi.smul_apply,SetLike.val_smul,mul_smul_comm,smul_mul_assoc,
      RingHom.id_apply,Finset.smul_sum]

theorem join_one (U : Submodule F (Mat F n)) (L R : Fin j → Mat F n)
    (i : Fin j) (X : Mat F n) (h : X ∈ U) :
    L i * X * R i ∈ LinearMap.range (joinCopies U L R) := by
  refine ⟨fun k => if i = k then ⟨X,h⟩ else 0,?_⟩
  change (∑ k, L k * ((if i = k then ⟨X,h⟩ else 0 : U) : Mat F n) * R k) = _
  rw [sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Ne.symm hki]
  · simp

/-- Lemma 4.2, including linear maps producing every summand. -/
theorem covering [Fintype F] (U : Submodule F (Mat F n))
    {α : ℝ} (hd : α*n*n ≤ (finrank F U:ℝ))
    (hj : 3 ≤ ((j:ℝ)*α-2)*n-7*j) :
    ∃ (L R : Fin j → Mat F n) (b : Fin j → (Mat F n →ₗ[F] Mat F n)),
      (∀ i, IsUnit (L i) ∧ IsUnit (R i)) ∧ (∀ i X, b i X ∈ U) ∧
      ∀ X, X = ∑ i, L i * b i X * R i := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have e : (n:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [e] at hj
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hw : (finrank F (orth U):ℝ) ≤ (1-α)*n*n := by
    have eq : (finrank F U:ℝ) + finrank F (orth U) = (n:ℝ)*n := by exact_mod_cast dim_orth U
    linarith only [eq,hd]
  obtain ⟨p,hp⟩ := simultaneous (orth U) hn hw hj
  let L (i : Fin j) := (p i).2.valᵀ
  let R (i : Fin j) := (p i).1.val
  let T := joinCopies U L R
  have full : LinearMap.range T = ⊤ := by
    apply top_of_orth
    intro Z hZ
    apply hp
    intro i
    apply (mem_orth _ _).mpr
    intro X hX
    have e := (mem_orth _ _).mp hZ _ (join_one U L R i X hX)
    change Matrix.trace (X * (R i * Z * L i)) = 0
    simp only [Matrix.mul_assoc] at e ⊢
    rw [Matrix.trace_mul_comm (L i)] at e
    simpa only [Matrix.mul_assoc] using e
  obtain ⟨u,hu⟩ := T.exists_rightInverse_of_surjective full
  refine ⟨L,R,fun i => U.subtype.comp ((LinearMap.proj i).comp u),?_,?_,?_⟩
  · exact fun i => ⟨(Matrix.isUnit_transpose _).mpr (p i).2.isUnit,(p i).1.isUnit⟩
  · exact fun i X => (u X i).property
  · intro X
    exact (DFunLike.congr_fun hu X).symm
end
end Agreement
