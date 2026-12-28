import ThreeSlices
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.DirectSum.Module

/-!
# Rigidity of the minimum-rank matrices

The lower bound for all subspaces forces every linearly independent family
of rank k matrices to have independent output spaces and to realize every
tuple of outputs on a single input. Consequently a rank k matrix in its
span can use only one summand. Over a two-element field it must itself be
one of the family. Thus if there are d minima in dimension d, they form a
basis with the two directness properties of the block normal form.
-/

namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W ι : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
  [FiniteDimensional F V] [FiniteDimensional F W]

variable {k : ℕ}

/-- The sum map from the direct sum of the subspaces is onto their span.
If the span is large enough, the map is also injective. -/
private theorem independent_outputs [Fintype ι] (R : ι → Submodule F W)
    (h : (∑ i, finrank F (R i)) ≤ finrank F (iSup R : Submodule F W)) :
    iSupIndep R := by
  let e := DirectSum.linearEquivFunOnFintype F ι (fun i => ↥(R i))
  haveI : FiniteDimensional F (Π₀ i, ↥(R i)) :=
    FiniteDimensional.of_injective e.toLinearMap e.injective
  let f := DFinsupp.lsum ℕ (fun i => (R i).subtype)
  have he : finrank F (Π₀ i, ↥(R i)) = ∑ i, finrank F (R i) :=
    e.finrank_eq.trans (finrank_pi_fintype F)
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, ← he] at h
  change finrank F (Π₀ i, ↥(R i)) ≤ finrank F (LinearMap.range f) at h
  have hr := f.finrank_range_add_finrank_ker
  apply iSupIndep_of_dfinsupp_lsum_injective
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  change finrank F (LinearMap.ker f) = 0
  omega

omit [FiniteDimensional F V] [FiniteDimensional F W] in
/-- A vanishing condition on the generators extends to the span. -/
private theorem span_condition (A : ι → V →ₗ[F] W) (X : Submodule F V)
    (P : Submodule F W) (h : ∀ i, ∀ x ∈ X, A i x ∈ P) :
    ∀ B ∈ Submodule.span F (Set.range A), X.map B ≤ P := by
  rintro B hB _ ⟨x,hx,rfl⟩
  have he : Submodule.span F (Set.range A) ≤ P.comap (LinearMap.applyₗ x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i x hx
  exact he hB

/-- Apply the cost bound to the span of an independent family, first
keeping the full input, then keeping the common kernel. -/
private theorem independent_minima [Fintype ι] (M : Submodule F (V →ₗ[F] W))
    (h : ∀ N : Submodule F (V →ₗ[F] W), N ≤ M →
      ∀ (X : Submodule F V) (P : Submodule F W),
      (∀ B ∈ N, X.map B ≤ P) → k * finrank F N ≤ finrank F (V ⧸ X) + finrank F P)
    (A : ι → V →ₗ[F] W) (ha : ∀ i, A i ∈ M)
    (hi : LinearIndependent F A) (hr : ∀ i, rk (A i) = k) :
    iSupIndep (fun i => LinearMap.range (A i)) ∧
      Function.Surjective (fun v => fun i => (A i).rangeRestrict v) := by
  let N := Submodule.span F (Set.range A)
  let R := fun i => LinearMap.range (A i)
  have hN : N ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ha i
  have hdim : (∑ i, finrank F (R i)) = k * finrank F N := by
    have hr' : ∀ i, finrank F (R i) = k := hr
    simp only [hr',sum_const,card_univ,smul_eq_mul,N,finrank_span_eq_card hi,mul_comm]
  constructor
  · have ho := h N hN ⊤ (iSup R) (span_condition A _ _ (fun i x _ =>
      (le_iSup R i) (LinearMap.mem_range_self (A i) x)))
    have htop : finrank F (V ⧸ (⊤ : Submodule F V)) = 0 := by
      have hq := (⊤ : Submodule F V).finrank_quotient_add_finrank
      rw [finrank_top] at hq
      omega
    rw [htop, zero_add] at ho
    exact independent_outputs R (hdim.trans_le ho)
  · let f : V →ₗ[F] ((i : ι) → R i) := LinearMap.pi (fun i => (A i).rangeRestrict)
    have hker : ∀ i, ∀ x ∈ LinearMap.ker f, A i x ∈ (⊥ : Submodule F W) := by
      intro i x hx
      exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hx) i)
    have hq := h N hN (LinearMap.ker f) ⊥ (span_condition A _ _ hker)
    rw [finrank_bot, add_zero, ← hdim, ← finrank_pi_fintype F] at hq
    have h1 := (LinearMap.ker f).finrank_quotient_add_finrank
    have h2 := f.finrank_range_add_finrank_ker
    change Function.Surjective f
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have h3 := (LinearMap.range f).finrank_le
    omega

omit [FiniteDimensional F V] in
/-- Over the binary field, no other minimum can be hidden in this span.
A nonzero coefficient at i allows every output of A i to be realized by B,
by making all the other outputs zero. Equal ranks then force equal ranges. -/
private theorem minimum_in_span [Fintype F] [Fintype ι] (hq : Fintype.card F = 2)
    (hk : 0 < k) (A : ι → V →ₗ[F] W) (hr : ∀ i, rk (A i) = k)
    (ho : iSupIndep (fun i => LinearMap.range (A i)))
    (hs : Function.Surjective (fun v => fun i => (A i).rangeRestrict v))
    (B : V →ₗ[F] W) (hrB : rk B = k) (hB : B ∈ Submodule.span F (Set.range A)) :
    ∃ i, A i = B := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hB
  have hc1 : ∀ i, c i ≠ 0 → c i = 1 := by
    intro i hi
    have hu : ({0,1} : Finset F) = univ := eq_univ_of_card _ ((card_pair zero_ne_one).trans hq.symm)
    have hmem : c i ∈ ({0,1} : Finset F) := hu.symm ▸ mem_univ (c i)
    simpa [hi] using hmem
  have he (i : ι) (hi : c i ≠ 0) : LinearMap.range (A i) = LinearMap.range B := by
    apply Submodule.eq_of_le_of_finrank_le _ (hrB.trans (hr i).symm).le
    intro w hw
    obtain ⟨x,hx⟩ := hs (Pi.single i (⟨w,hw⟩ : LinearMap.range (A i)))
    refine ⟨x,?_⟩
    rw [← hc, LinearMap.sum_apply, sum_eq_single i]
    · have hxi := congrFun hx i
      rw [Pi.single_eq_same] at hxi
      rw [hc1 i hi, one_smul]
      exact congrArg Subtype.val hxi
    · intro j _ hj
      have hxj := congrFun hx j
      rw [Pi.single_eq_of_ne hj] at hxj
      rw [LinearMap.smul_apply, show A j x = 0 from congrArg Subtype.val hxj, smul_zero]
    · simp
  have hn : ∃ i, c i ≠ 0 := by
    by_contra! hz
    have hz' : B = 0 := by rw [← hc]; simp [hz]
    rw [hz',rk,LinearMap.range_zero,finrank_bot] at hrB
    omega
  obtain ⟨i,hi⟩ := hn
  have hu : ∀ j, j ≠ i → c j = 0 := by
    intro j hji
    by_contra hj
    have hd : Disjoint (LinearMap.range (A j)) (LinearMap.range (A i)) :=
      ho.pairwiseDisjoint hji
    rw [he i hi,he j hj,disjoint_self] at hd
    rw [rk,hd,finrank_bot] at hrB
    omega
  refine ⟨i,?_⟩
  rw [← hc, sum_eq_single i (fun j _ hj => by rw [hu j hj,zero_smul])
    (by simp), hc1 i hi, one_smul]

/-- Structural step in the forward implication of Theorem 3.2.
Here M is the matrix space. The cost hypothesis is used only twice per
independent family, on the full input and on the common kernel. -/
theorem minima_basis [Fintype F] (M : Submodule F (V →ₗ[F] W)) (k : ℕ)
    (hk : 0 < k) (hq : Fintype.card F = 2)
    (hc : Nat.card {A : M // rk A.val = k} = finrank F M)
    (h : ∀ N : Submodule F (V →ₗ[F] W), N ≤ M →
      ∀ (X : Submodule F V) (P : Submodule F W),
      (∀ A ∈ N, X.map A ≤ P) → k * finrank F N ≤ finrank F (V ⧸ X) + finrank F P) :
    ∃ A : Basis (Fin (finrank F M)) F M, (∀ i, rk (A i).val = k) ∧
      iSupIndep (fun i => LinearMap.range (A i).val) ∧
      Function.Surjective (fun v => fun i => (A i).val.rangeRestrict v) := by
  let s : Set M := {A | rk A.val = k}
  obtain ⟨t,ht,he,hi⟩ := exists_linearIndependent F s
  haveI : Finite t := hi.finite
  letI : Fintype t := Fintype.ofFinite t
  let A : t → V →ₗ[F] W := fun i => i.val.val
  have hA : LinearIndependent F A := hi.map' M.subtype M.ker_subtype
  have hr : ∀ i, rk (A i) = k := fun i => ht i.property
  obtain ⟨ho,hs⟩ := independent_minima M h A (fun i => i.val.property) hA hr
  -- No minimum was omitted when passing to an independent subfamily.
  have hts : t = s := by
    refine Set.Subset.antisymm ht ?_
    intro B hB
    have hBt : B ∈ Submodule.span F (Set.range ((↑) : t → M)) := by
      rw [Subtype.range_coe,he]
      exact Submodule.subset_span hB
    obtain ⟨c,hc'⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hBt
    have hBa : B.val ∈ Submodule.span F (Set.range A) := by
      apply (Submodule.mem_span_range_iff_exists_fun F).mpr
      refine ⟨c,?_⟩
      have hh := congrArg (fun z => M.subtype z) hc'
      simp only [map_sum,map_smul] at hh
      exact hh
    obtain ⟨i,hi'⟩ := minimum_in_span hq hk A hr ho hs B.val hB hBa
    have hBi : i.val = B := Subtype.ext hi'
    exact hBi ▸ i.property
  have hcard : Fintype.card t = finrank F M := by
    rw [← Nat.card_eq_fintype_card,hts]
    exact hc
  -- Reindex to the dimension of M, also covering the zero-dimensional case.
  have htop : Submodule.span F (Set.range ((↑) : t → M)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hi).trans hcard)
  let b := Basis.mk hi htop.ge
  let e := b.indexEquiv (finBasis F M)
  let C := b.reindex e
  have hC : ∀ i, rk (C i).val = k := by
    intro i
    unfold C b
    rw [Basis.reindex_apply, Basis.mk_apply]
    exact hr (e.symm i)
  refine ⟨C,hC,?_⟩
  exact independent_minima M h (fun i => (C i).val) (fun i => (C i).property)
    (C.linearIndependent.map' M.subtype M.ker_subtype) hC

end
end ThreeSlices
