import Agreement.Core
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Counting large kernels using ordered independent witnesses. -/
namespace Agreement
noncomputable section
open Finset Module
open scoped Classical

abbrev Mat (F : Type) (n : ℕ) := Matrix (Fin n) (Fin n) F
abbrev Col (F : Type) (n : ℕ) := Fin n → F

variable {F : Type} [Field F] [Fintype F] {m n t : ℕ}

theorem finiteSpace (F V : Type) [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : Finite V :=
  Finite.of_injective _ (finBasis F V).equivFun.injective

theorem sizeHom {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    Nat.card (V →ₗ[F] W) = Fintype.card F ^ (finrank F V * finrank F W) := by
  rw [Module.natCard_eq_pow_finrank (K := F), finrank_linearMap, Nat.card_eq_fintype_card]

@[simp] theorem dimCol (F : Type) [Field F] (n : ℕ) : finrank F (Col F n) = n := by
  simp [Col]

@[simp] theorem dimMat (F : Type) [Field F] (n : ℕ) : finrank F (Mat F n) = n*n := by
  have e : Mat F n ≃ₗ[F] (Col F n →ₗ[F] Col F n) := Matrix.toLin'
  rw [e.finrank_eq, finrank_linearMap, dimCol]

def nullity (A : Mat F n) : ℕ := finrank F (LinearMap.ker (Matrix.toLin' A))

/-- The maps that annihilate a fixed independent tuple descend to the quotient. -/
theorem annihilator_count (v : Fin t → Col F n) (hv : LinearIndependent F v) :
    #{A : Mat F n | ∀ i, Matrix.toLin' A (v i) = 0} ≤
      (Fintype.card F)^((n-t)*n) := by
  let U := Submodule.span F (Set.range v)
  have hu : finrank F U = t := by simpa using finrank_span_eq_card hv
  have hx := U.finrank_quotient_add_finrank
  rw [hu, dimCol] at hx
  let S := {A : Mat F n // ∀ i, Matrix.toLin' A (v i) = 0}
  have van (a : S) : U ≤ LinearMap.ker (Matrix.toLin' a.val) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact a.property i
  let D : S → ((Col F n ⧸ U) →ₗ[F] Col F n) := fun a =>
    U.liftQ (Matrix.toLin' a.val) (van a)
  have inj : Function.Injective D := by
    intro a b h
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun h (Submodule.Quotient.mk x)
  letI : Finite ((Col F n ⧸ U) →ₗ[F] Col F n) := finiteSpace F _
  have h := Nat.card_le_card_of_injective D inj
  rw [sizeHom,dimCol,show finrank F (Col F n ⧸ U) = n-t by omega] at h
  simpa only [S, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

/-- Each kernel of dimension at least t contributes many certificates. -/
theorem many_certificates (A : Mat F n) (h : t ≤ nullity A) :
    (Fintype.card F)^((t-1)*t) ≤
    #{v : Fin t → Col F n | LinearIndependent F v ∧ ∀ i, Matrix.toLin' A (v i) = 0} := by
  let K := LinearMap.ker (Matrix.toLin' A)
  let B := {w : Fin t → K // LinearIndependent F w}
  let C := {v : Fin t → Col F n // LinearIndependent F v ∧ ∀ i, Matrix.toLin' A (v i) = 0}
  let f : B → C := fun w =>
    ⟨K.subtype ∘ w.val, w.property.map' K.subtype K.ker_subtype, fun i => (w.val i).property⟩
  have inj : Function.Injective f := by
    intro w z e
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun (congrArg Subtype.val e) i
  have hc := Nat.card_le_card_of_injective f inj
  change t ≤ finrank F K at h
  unfold B C at hc
  rw [card_linearIndependent h, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  refine le_trans ?_ hc
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rw [pow_mul]
  have pc : (∏ _ : Fin t, q^(t-1)) = (q^(t-1))^t := by simp
  rw [← pc]
  apply Finset.prod_le_prod'
  intro i _
  have small : q^i.val ≤ q^(t-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have it := i.isLt
  have large : q^(t-1)*2 ≤ q^finrank F K := by
    calc
      _ ≤ q^(t-1)*q := Nat.mul_le_mul_left _ hq
      _ = q^(t-1+1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  change q^(t-1) ≤ q^finrank F K - q^i.val
  omega

theorem large_kernels (F : Type) [Field F] [Fintype F] (ht : t ≤ n) :
    #{A : Mat F n | t ≤ nullity A} * (Fintype.card F)^((t-1)*t) ≤
      (Fintype.card F)^(n*n) := by
  let q := Fintype.card F
  let S := univ.filter (fun A : Mat F n => t ≤ nullity A)
  let valid (A : Mat F n) (v : Fin t → Col F n) :=
    LinearIndependent F v ∧ ∀ i, Matrix.toLin' A (v i) = 0
  calc
    _ = ∑ _A ∈ S, q^((t-1)*t) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ A ∈ S, ∑ v, if valid A v then (1:ℕ) else 0 := by
      refine sum_le_sum fun A hA => ?_
      rw [sum_boole, Nat.cast_id]
      exact many_certificates A (mem_filter.mp hA).2
    _ = ∑ v, ∑ A ∈ S, if valid A v then (1:ℕ) else 0 := sum_comm
    _ ≤ ∑ _v : Fin t → Col F n, q^((n-t)*n) := by
      refine sum_le_sum fun v _ => ?_
      rw [sum_boole, Nat.cast_id]
      by_cases hv : LinearIndependent F v
      · refine le_trans (card_le_card ?_) (annihilator_count v hv)
        exact fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2⟩
      · simp [valid,hv]
    _ = q^(n*n) := by
      simp only [sum_const, card_univ, smul_eq_mul, Col, Fintype.card_fun, Fintype.card_fin]
      change (q^n)^t * q^((n-t)*n) = q^(n*n)
      rw [← pow_mul, ← pow_add, Nat.sub_mul, mul_comm n t, Nat.add_sub_of_le (Nat.mul_le_mul_right n ht)]
end
end Agreement
