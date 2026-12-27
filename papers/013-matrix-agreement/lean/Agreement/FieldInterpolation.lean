import Agreement.Interpolation
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Finite.Basic
namespace Agreement
noncomputable section
open Finset Module Polynomial
open scoped Classical Polynomial
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem basis_products {I J : Type} [Fintype I] [Fintype J] (b : Basis I F K)
    (l : J → (K →ₗ[F] F)) (z : J → K)
    (rep : ∀ i j, b i * b j = ∑ k, (l k (b i) * l k (b j)) • z k) :
    ∀ x y, x*y = ∑ k, (l k x * l k y) • z k := by
  have right (i : I) (y : K) : b i * y = ∑ k, (l k (b i) * l k y) • z k := by
    have e : LinearMap.mulLeft F (b i) = ∑ k, (l k).smulRight (l k (b i) • z k) := by
      apply b.ext
      intro j
      simp only [LinearMap.mulLeft_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,smul_smul]
      simpa only [mul_comm (l _ (b i))] using rep i j
    have h := DFunLike.congr_fun e y
    simpa only [LinearMap.mulLeft_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
      smul_smul,mul_comm (l _ y)] using h
  intro x y
  have e : LinearMap.mulRight F y = ∑ k, (l k).smulRight (l k y • z k) := by
    apply b.ext
    intro i
    simpa only [LinearMap.mulRight_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,smul_smul]
      using right i y
  simpa only [LinearMap.mulRight_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,smul_smul]
    using DFunLike.congr_fun e x

theorem interpolate_extension (pb : PowerBasis F K) {m : ℕ} (u : Fin m → F)
    (hu : Function.Injective u) (hm : 2*pb.dim-1 ≤ m) :
    Scheme (⊤ : Submodule F K) ⊤ (fun x y => x*y) m := by
  let l (k : Fin m) := pb.basis.constr F (fun i => (u k)^i.val)
  let z (k : Fin m) := aeval pb.gen (Lagrange.basis univ u k)
  refine ⟨Fin m,inferInstance,l,l,z,by simp,?_⟩
  suffices hi : ∀ i j, pb.basis i * pb.basis j =
      ∑ k, (l k (pb.basis i) * l k (pb.basis j)) • z k from
    fun x _ y _ => basis_products pb.basis l z hi x y
  intro i j
  let p : F[X] := X^(i.val+j.val)
  have he : p.degree < ↑(univ : Finset (Fin m)).card := by
    rw [card_univ,Fintype.card_fin]
    have hi := i.isLt
    have hj := j.isLt
    have e : i.val+j.val < m := by omega
    unfold p
    rw [degree_X_pow]
    exact_mod_cast e
  have h := congrArg (aeval pb.gen) (Lagrange.eq_interpolate hu.injOn he)
  rw [Lagrange.interpolate_apply,map_sum] at h
  unfold l z
  simp only [Basis.constr_basis]
  simp only [PowerBasis.coe_basis,← pow_add]
  simpa only [p,map_pow,aeval_X,map_mul,aeval_C,eval_pow,eval_X,Algebra.smul_def] using h

/-- An unconditional alternative when the base field provides enough distinct nodes. -/
theorem large_base (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (h : 2*finrank F K-1 ≤ Fintype.card F) :
    Scheme (⊤ : Submodule F K) ⊤ (fun x y => x*y) ((2*finrank F K-1 : ℕ):ℝ) := by
  let pb := Field.powerBasisOfFiniteOfSeparable F K
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2*finrank F K-1)) ≤ Fintype.card F by simpa using h)
  exact interpolate_extension pb u u.injective (by rw [pb.finrank])
end
end Agreement
