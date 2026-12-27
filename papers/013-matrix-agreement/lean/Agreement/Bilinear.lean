import Agreement.KernelCount

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F V Y : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y] {n w : ℕ}

/-- An explicit family of separated linear forms, valid on the specified subspaces. -/
def Scheme (D S : Submodule F V) (f : V → V → Y) (b : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (l m : I → (V →ₗ[F] F)) (z : I → Y),
    (Fintype.card I : ℝ) ≤ b ∧
    ∀ x ∈ D, ∀ y ∈ S, f x y = ∑ i, (l i x * m i y) • z i

theorem Scheme.mono {D S : Submodule F V} {f : V → V → Y} {a b : ℝ}
    (h : Scheme D S f a) (e : a ≤ b) : Scheme D S f b := by
  obtain ⟨I,fi,l,m,z,hb,eq⟩ := h
  exact ⟨I,fi,l,m,z,hb.trans e,eq⟩

theorem Scheme.add {D S : Submodule F V} {f g : V → V → Y} {a b : ℝ}
    (h : Scheme D S f a) (k : Scheme D S g b) :
    Scheme D S (fun x y => f x y + g x y) (a+b) := by
  obtain ⟨I,fi,l,m,z,hb,eq⟩ := h
  obtain ⟨J,fj,L,M,Z,kb,eq'⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim l L,Sum.elim m M,Sum.elim z Z,?_,?_⟩
  · rw [Fintype.card_sum,Nat.cast_add]
    exact add_le_add hb kb
  · intro x hx y hy
    dsimp only
    rw [eq x hx y hy,eq' x hx y hy,Fintype.sum_sum_type]
    rfl

theorem residual_scheme [FiniteDimensional F V] {J : Type} [Fintype J] (D S : Submodule F V)
    (u : J → (V →ₗ[F] F)) (E : J → V →ₗ[F] Y) (b : ℝ)
    (bound : ∀ j, (finrank F (LinearMap.range (E j)) : ℝ) ≤ b) :
    Scheme D S (fun x y => ∑ j, u j x • E j y) (Fintype.card J * b) := by
  let M (j : J) := LinearMap.range (E j)
  let B (j : J) := finBasis F (M j)
  let T (j : J) := Fin (finrank F (M j))
  refine ⟨Σ j, T j, inferInstance,fun i => u i.1,
    fun i => ((B i.1).coord i.2).comp (E i.1).rangeRestrict,
    fun i => (B i.1 i.2).val,?_,?_⟩
  · simp only [Fintype.card_sigma,T,Fintype.card_fin,Nat.cast_sum]
    exact error_count E b bound
  · intro x _ y _
    rw [Fintype.sum_sigma]
    exact repair E (fun j => u j x) y

/-- Distribution of the left basis coefficients costs only one copy
of each original product. -/
theorem sum_correction {J : Type} [Fintype J] (v : J → Mat F n)
    (π : Mat F n →ₗ[F] Y) (C : Fin w → Y) (f : Fin w → J → F)
    (m : Fin w → (Mat F n →ₗ[F] F)) (E : J → (Mat F n →ₗ[F] Y))
    (u : J → (Mat F n →ₗ[F] F)) (A X : Mat F n)
    (ha : ∑ j, u j A • v j = A)
    (he : ∀ j, π (v j * X) = (∑ i, (f i j * m i X) • C i) + E j X) :
    π (A*X) = (∑ i, (((∑ j, f i j • u j) : Mat F n →ₗ[F] F) A * m i X) • C i) +
      (∑ j, u j A • E j X) := by
  conv_lhs => rw [← ha]
  rw [sum_mul,map_sum]
  simp only [smul_mul_assoc,map_smul,he,smul_add,Finset.smul_sum,sum_add_distrib,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,smul_smul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,Finset.sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm,mul_assoc]
end
end Agreement
