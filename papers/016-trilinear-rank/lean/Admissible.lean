import Balance

/-!
# Contraction slices and the balanced distribution

In the paper the target space of the bilinear map is the dual of the third
input. An element of the dual of the target therefore acts by evaluation
at an actual third input. See `ContractionSlices.trilinear` below.

We enlarge the vanishing product one coordinate at a time. At each step
we choose a basis *from* a generating set of contractions. Its dual
coordinates split off the corresponding slices. No maximality argument
or field size assumption is needed for this part.
-/

namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical

variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]

/-- An outcome records the actual maps and witnesses for all three kinds
of contractions. The bilinear factors A, B and f are unrestricted. -/
structure ContractionSlices (T : U →ₗ[F] V →ₗ[F] W) where
  m : ℕ
  n : ℕ
  k : ℕ
  v : Fin m → V
  φ : Fin m → Dual F W
  A : Fin m → V →ₗ[F] W
  u : Fin n → U
  ψ : Fin n → Dual F W
  B : Fin n → U →ₗ[F] W
  f : Fin k → U →ₗ[F] V →ₗ[F] F
  a : Fin k → U
  b : Fin k → V
  expansion : ∀ x y, T x y =
      (∑ i, φ i (T x (v i)) • A i y) +
      (∑ i, ψ i (T (u i) y) • B i x) +
      (∑ i, f i x y • T (a i) (b i))

/-- The counts are exact, with no charge for the unspecified bilinear factors. -/
def Admissible (T : U →ₗ[F] V →ₗ[F] W) (m n k : ℕ) : Prop :=
  ∃ d : ContractionSlices T, d.m = m ∧ d.n = n ∧ d.k = k

variable {m n k : ℕ} {T : U →ₗ[F] V →ₗ[F] W}

theorem Admissible.slices (h : Admissible T m n k) : Slices T m n k := by
  obtain ⟨d,rfl,rfl,rfl⟩ := h
  exact ⟨fun i => (d.φ i).comp (T.flip (d.v i)), d.A,
    fun i => (d.ψ i).comp (T (d.u i)), d.B, d.f,
    fun i => T (d.a i) (d.b i), d.expansion⟩

/-- For a dual-valued T, the separated factors really are obtained by fixing
two inputs of the trilinear form, including in the first two orientations. -/
theorem ContractionSlices.trilinear [FiniteDimensional F W]
    {G : U →ₗ[F] V →ₗ[F] Dual F W} (d : ContractionSlices G) :
    ∃ (w : Fin d.m → W) (z : Fin d.n → W), ∀ x y t,
      G x y t = (∑ i, G x (d.v i) (w i) * d.A i y t) +
        (∑ i, G (d.u i) y (z i) * d.B i x t) +
        (∑ i, d.f i x y * G (d.a i) (d.b i) t) := by
  refine ⟨fun i => (evalEquiv F W).symm (d.φ i),
    fun i => (evalEquiv F W).symm (d.ψ i), ?_⟩
  intro x y t
  have he := congrArg (fun l : Dual F W => l t) (d.expansion x y)
  simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, apply_evalEquiv_symm_apply] using he

/-- Reversing the inputs swaps the first two counts and preserves
the explicitly witnessed contractions. -/
theorem Admissible.flip (h : Admissible T m n k) : Admissible T.flip n m k := by
  obtain ⟨d,rfl,rfl,rfl⟩ := h
  refine ⟨⟨d.n,d.m,d.k,d.u,d.ψ,d.B,d.v,d.φ,d.A,fun i => (d.f i).flip,d.b,d.a,
    ?_⟩,rfl,rfl,rfl⟩
  intro y x
  simp only [LinearMap.flip_apply, add_comm (∑ i, d.ψ i (T (d.u i) y) • d.B i x)]
  exact d.expansion x y

/-- The other adjacent transposition interchanges the second and third
directions of a trilinear form, retaining the exact counts. -/
theorem Admissible.flip_last [FiniteDimensional F W]
    {G : U →ₗ[F] V →ₗ[F] Dual F W} (h : Admissible G m n k) :
    Admissible (LinearMap.lflip.comp G) m k n := by
  obtain ⟨d,rfl,rfl,rfl⟩ := h
  obtain ⟨w,z,he⟩ := d.trilinear
  refine ⟨⟨d.m,d.k,d.n,w,fun i => Dual.eval F V (d.v i),fun i => (d.A i).flip,
    d.a,fun i => Dual.eval F V (d.b i),d.f,d.B,d.u,z,?_⟩,rfl,rfl,rfl⟩
  intro x t
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, LinearMap.lflip_apply, LinearMap.flip_apply,
    Dual.eval_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [add_right_comm]
  simpa only [mul_comm] using he x y t

section UniformPairs
variable [Fintype U] [Fintype V]

/-- Uniform vanishing pairs, the sample space for both tilted ranks. -/
abbrev VanishingPair (T : U →ₗ[F] V →ₗ[F] W) :=
  {p : U × V // T p.1 p.2 = 0}

private theorem sum_pairs (T : U →ₗ[F] V →ₗ[F] W) (f : U → V → ℝ) :
    (∑ p : VanishingPair T, f p.val.1 p.val.2) =
      ∑ x, ∑ y, if T x y = 0 then f x y else 0 := by
  rw [← Fintype.sum_prod_type' (fun x y => if T x y = 0 then f x y else 0)]
  simp only [← sum_filter]
  exact (sum_subtype _ (p := fun p : U × V => T p.1 p.2 = 0)
    (fun p => by simp) (fun p => f p.1 p.2)).symm

/-- Both tilted ranks are means on the very same set of uniform pairs.
The first term below weights x by the number of partners y, and the second
term weights y by the number of partners x. -/
theorem tiltedRank_pairs (T : U →ₗ[F] V →ₗ[F] W) :
    tiltedRank T = (∑ p : VanishingPair T, (rk (T p.val.1) : ℝ)) /
      Fintype.card (VanishingPair T) ∧
    tiltedRank T.flip = (∑ p : VanishingPair T, (rk (T.flip p.val.2) : ℝ)) /
      Fintype.card (VanishingPair T) := by
  have hm : (Fintype.card (VanishingPair T) : ℝ) = mass T := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_pairs T (fun _ _ => 1)
  rw [tiltedRank, tiltedRank, hm, mass_flip,
    sum_pairs T (fun x _ => rk (T x)), sum_pairs T (fun _ y => rk (T.flip y))]
  constructor
  · simp only [vol,sum_mul,ite_mul,one_mul,zero_mul,LinearMap.flip_apply]
  · congr 1
    rw [sum_comm]
    simp only [vol,sum_mul,ite_mul,one_mul,zero_mul,LinearMap.flip_apply]

end UniformPairs

variable [FiniteDimensional F U] [FiniteDimensional F V] [FiniteDimensional F W]

/-- Extract a basis of the span, with every basis vector in the original set. -/
private theorem basis_from_set (s : Set U) :
    ∃ b : Basis (Fin (finrank F (Submodule.span F s))) F (Submodule.span F s),
      ∀ i, (b i : U) ∈ s := by
  obtain ⟨t, hts, he, hi⟩ := exists_linearIndependent F s
  have he' : Submodule.span F (Set.range ((↑) : t → U)) = Submodule.span F s := by
    rwa [Subtype.range_coe]
  let b := (Basis.span hi).map (LinearEquiv.ofEq _ _ he')
  let e := b.indexEquiv (finBasis F (Submodule.span F s))
  refine ⟨b.reindex e, ?_⟩
  intro i
  rw [Basis.reindex_apply]
  unfold b
  rw [Basis.map_apply]
  change ((Basis.span hi) (e.symm i) : U) ∈ s
  rw [Basis.span_apply]
  exact hts (e.symm i).property

omit [FiniteDimensional F U] [FiniteDimensional F V] in
/-- Dual basis coordinates are evaluations on the corresponding basis. -/
private theorem dual_coordinates (b : Basis (Fin m) F U) (g : Dual F U →ₗ[F] V) :
    ∃ a : Fin m → V, ∀ h : Dual F U, (∑ i, h (b i) • a i) = g h := by
  refine ⟨fun i => g (b.dualBasis i), ?_⟩
  intro h
  have hex := congrArg (fun z => g z) (b.dualBasis.sum_repr h)
  simpa only [map_sum, map_smul, Basis.dualBasis_repr] using hex

/-- Choose independent functionals from s and split off their coordinates.
The remaining linear map d takes values in their common kernel. -/
private theorem split_coordinates (L : Submodule F U) (s : Set (Dual F U))
    (hs : s ⊆ L.dualAnnihilator) :
    ∃ (m : ℕ) (l : Fin m → Dual F U) (a : Fin m → U) (d : U →ₗ[F] U),
      m ≤ finrank F (U ⧸ L) ∧ (∀ i, l i ∈ s) ∧
      (∀ x, (∑ i, l i x • a i) + d x = x) ∧
      (∀ x, ∀ φ ∈ s, φ (d x) = 0) := by
  let K := Submodule.span F s
  have hK : K ≤ L.dualAnnihilator := Submodule.span_le.mpr hs
  obtain ⟨b,hb⟩ := basis_from_set (F := F) s
  let e : U →ₗ[F] Dual F K := K.dualRestrict.comp (evalEquiv F U).toLinearMap
  have he : Function.Surjective e :=
    Subspace.dualRestrict_surjective.comp (evalEquiv F U).surjective
  obtain ⟨g,hg⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he)
  let d := LinearMap.id - g.comp e
  obtain ⟨a,ha⟩ := dual_coordinates (U := ↥K) b g
  refine ⟨finrank F K, fun i => b i, a, d,
    (Submodule.finrank_mono hK).trans_eq (Subspace.quotEquivAnnihilator L).finrank_eq.symm,
    hb, ?_, ?_⟩
  · intro x
    change (∑ i, e x (b i) • a i) + (x - g (e x)) = x
    rw [ha, add_sub_cancel]
  · intro x φ hφ
    have hx : e (d x) = 0 := by
      change e (x - g (e x)) = 0
      rw [map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply, sub_self]
    change e (d x) ⟨φ, Submodule.subset_span hφ⟩ = 0
    rw [hx, LinearMap.zero_apply]

omit [FiniteDimensional F V] [FiniteDimensional F W] in
/-- Enlarge the first retained space to the common kernel of the contractions
cut out by the other two spaces. The linear map d lands in this kernel. -/
private theorem input_step (T : U →ₗ[F] V →ₗ[F] W)
    (L : Submodule F U) (Y : Submodule F V) (P : Submodule F W)
    (hy : ∀ u ∈ L, Y.map (T u) ≤ P) :
    ∃ (m : ℕ) (v : Fin m → V) (φ : Fin m → Dual F W) (a : Fin m → U)
      (d : U →ₗ[F] U), m ≤ finrank F (U ⧸ L) ∧
      (∀ x, (∑ i, φ i (T x (v i)) • a i) + d x = x) ∧
      (∀ x, Y.map (T (d x)) ≤ P) := by
  let s : Set (Dual F U) :=
    {l | ∃ (v : Y) (φ : P.dualAnnihilator), l = (φ : Dual F W).comp (T.flip v)}
  have hs : s ⊆ L.dualAnnihilator := by
    rintro _ ⟨v,φ,rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    exact (Submodule.mem_dualAnnihilator _).mp φ.property _
      (hy x hx (Submodule.mem_map_of_mem v.property))
  obtain ⟨m,l,a,d,hm,hl,he,hk⟩ := split_coordinates L s hs
  change ∀ i, ∃ (v : Y) (φ : P.dualAnnihilator),
    l i = (φ : Dual F W).comp (T.flip v) at hl
  choose v φ h using hl
  refine ⟨m,fun i => v i,fun i => φ i,a,d,hm,?_,?_⟩
  · intro x
    have := he x
    simp_rw [h] at this
    exact this
  · rintro x _ ⟨y,hy',rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P _).mp
    intro f hf
    exact hk x (f.comp (T.flip y)) ⟨⟨y,hy'⟩,⟨f,hf⟩,rfl⟩

omit [FiniteDimensional F U] [FiniteDimensional F V] in
/-- The basis of the output space is chosen from actual values of the
remaining bilinear map, which are still values of the original map. -/
private theorem output_step (G : U →ₗ[F] V →ₗ[F] W) (P : Submodule F W)
    (hP : ∀ x y, G x y ∈ P) :
    ∃ (k : ℕ) (a : Fin k → U) (b : Fin k → V)
      (f : Fin k → U →ₗ[F] V →ₗ[F] F), k ≤ finrank F P ∧
      ∀ x y, G x y = ∑ i, f i x y • G (a i) (b i) := by
  let s : Set W := {w | ∃ x y, w = G x y}
  let H := Submodule.span F s
  have hH : H ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    exact hP x y
  obtain ⟨c,hc⟩ := basis_from_set (F := F) s
  change ∀ i, ∃ x y, (c i : W) = G x y at hc
  choose a b h using hc
  obtain ⟨g,hg⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
  refine ⟨finrank F H, a, b, fun i => G.compr₂ ((c.coord i).comp g),
    Submodule.finrank_mono hH, ?_⟩
  intro x y
  let z : H := ⟨G x y, Submodule.subset_span (show G x y ∈ s from ⟨x,y,rfl⟩)⟩
  have he : H.subtype (g (G x y)) = G x y := by
    change H.subtype ((g.comp H.subtype) z) = H.subtype z
    rw [hg, LinearMap.id_apply]
  have hx := congrArg (fun w => H.subtype w) (c.sum_repr (g (G x y)))
  simp only [map_sum, map_smul, he, Submodule.subtype_apply, h] at hx
  exact hx.symm

/-- The subspace certificate produces a decomposition by contractions,
without increasing any of the three directional counts. -/
theorem admissible_of_subspaces (T : U →ₗ[F] V →ₗ[F] W)
    (L : Submodule F U) (Y : Submodule F V) (P : Submodule F W)
    (hy : ∀ u ∈ L, Y.map (T u) ≤ P) :
    ∃ m n k : ℕ, Admissible T m n k ∧ m ≤ finrank F (U ⧸ L) ∧
      n ≤ finrank F (V ⧸ Y) ∧ k ≤ finrank F P := by
  obtain ⟨m,v,φ,a,dx,hm,hx,hxP⟩ := input_step T L Y P hy
  have hflip : ∀ y ∈ Y, (LinearMap.range dx).map (T.flip y) ≤ P := by
    rintro y hy' _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact hxP x (Submodule.mem_map_of_mem hy')
  obtain ⟨n,u,ψ,b,dy,hn,hy',hyP⟩ := input_step T.flip Y (LinearMap.range dx) P hflip
  let G := (T.comp dx).compl₂ dy
  have hg : ∀ x y, G x y ∈ P := fun x y =>
    hyP y (Submodule.mem_map_of_mem (LinearMap.mem_range_self dx x))
  obtain ⟨k,c,e,f,hk,hz⟩ := output_step G P hg
  refine ⟨m,n,k,⟨⟨m,n,k,v,φ,fun i => T (a i),u,ψ,
    fun i => (T.flip (b i)).comp dx,f,fun i => dx (c i),fun i => dy (e i),?_⟩,
    rfl,rfl,rfl⟩,hm,hn,hk⟩
  intro x y
  have hx' := congrArg (fun z => T z y) (hx x)
  have hy'' := congrArg (fun z => T (dx x) z) (hy' y)
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.flip_apply] at hx' hy''
  change T x y = (∑ i, φ i (T x (v i)) • T (a i) y) +
    (∑ i, ψ i (T (u i) y) • T (dx x) (b i)) + (∑ i, f i x y • G (c i) (e i))
  rw [← hz, add_assoc]
  change _ = _ + (_ + T (dx x) (dy y))
  rw [hy'', hx']

omit [FiniteDimensional F U] in
/-- At most one dimension of the span for each generator. -/
private theorem span_size (R : Type) [Field R] [Module R U] (a : Fin m → U) :
    finrank R (Submodule.span R (Set.range a)) ≤ m := by
  exact (finrank_range_le_card (R := R) a).trans_eq (Fintype.card_fin m)

/-- The common kernel has codimension at most the number of linear forms. -/
private theorem common_kernel (l : Fin m → Dual F U) :
    ∃ L : Submodule F U, finrank F (U ⧸ L) ≤ m ∧ ∀ x ∈ L, ∀ i, l i x = 0 := by
  let K := Submodule.span F (Set.range l)
  refine ⟨K.dualCoannihilator, ?_, ?_⟩
  · have h₁ := K.dualCoannihilator.finrank_quotient_add_finrank
    have h₂ := Subspace.finrank_add_finrank_dualCoannihilator_eq K
    have h₃ : finrank F K ≤ m := span_size F l
    omega
  · intro x hx i
    exact (Submodule.mem_dualCoannihilator x).mp hx (l i)
      (Submodule.subset_span (Set.mem_range_self i))

omit [FiniteDimensional F W] in
/-- Each ordinary decomposition gives a vanishing product with no larger counts. -/
theorem Slices.subspaces (h : Slices T m n k) :
    ∃ (L : Submodule F U) (Y : Submodule F V) (P : Submodule F W),
      (∀ u ∈ L, Y.map (T u) ≤ P) ∧ finrank F (U ⧸ L) ≤ m ∧
        finrank F (V ⧸ Y) ≤ n ∧ finrank F P ≤ k := by
  obtain ⟨l,A,r,B,f,z,he⟩ := h
  obtain ⟨L,hL,hx⟩ := common_kernel l
  obtain ⟨Y,hY,hy⟩ := common_kernel r
  let P := Submodule.span F (Set.range z)
  refine ⟨L,Y,P,?_,hL,hY,span_size F z⟩
  rintro x hx' _ ⟨y,hy',rfl⟩
  rw [he]
  simp only [hx x hx',hy y hy',zero_smul,sum_const_zero,zero_add]
  exact P.sum_mem (fun i _ => P.smul_mem _ (Submodule.subset_span (Set.mem_range_self i)))

/-- Removing the contraction requirement cannot improve any componentwise
upper bound on the three counts. -/
theorem Slices.to_admissible (h : Slices T m n k) :
    ∃ i j l : ℕ, Admissible T i j l ∧ i ≤ m ∧ j ≤ n ∧ l ≤ k := by
  obtain ⟨L,Y,P,hP,hL,hY,hs⟩ := h.subspaces
  obtain ⟨i,j,l,hd,hi,hj,hl⟩ := admissible_of_subspaces T L Y P hP
  exact ⟨i,j,l,hd,hi.trans hL,hj.trans hY,hl.trans hs⟩

/-- Using only the first orientation requires exactly the dimension of
the matrix space, and that count can be achieved by contractions. -/
theorem admissible_first (T : U →ₗ[F] V →ₗ[F] W) :
    Admissible T (rk T) 0 0 ∧ ∀ m, Slices T m 0 0 → rk T ≤ m := by
  have lower : ∀ m, Slices T m 0 0 → rk T ≤ m := by
    intro m hm
    obtain ⟨L,Y,P,h,hL,hY,hP⟩ := hm.subspaces
    have hdim := Y.finrank_quotient_add_finrank
    have htop : Y = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    have hbot : P = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hP)
    rw [htop,hbot] at h
    have hker : L ≤ LinearMap.ker T := by
      intro x hx
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro y
      exact h x hx (Submodule.mem_map_of_mem (show y ∈ (⊤ : Submodule F V) from Submodule.mem_top))
    have := Submodule.finrank_mono hker
    have := T.finrank_range_add_finrank_ker
    have := L.finrank_quotient_add_finrank
    unfold rk
    omega
  have h : ∀ u ∈ LinearMap.ker T, (⊤ : Submodule F V).map (T u) ≤ ⊥ := by
    intro u hu
    rw [LinearMap.mem_ker.mp hu]
    simp
  obtain ⟨m,n,k,hd,hm,hn,hk⟩ := admissible_of_subspaces T _ _ _ h
  have he : finrank F (V ⧸ (⊤ : Submodule F V)) = 0 := by
    have htop := (⊤ : Submodule F V).finrank_quotient_add_finrank
    rw [finrank_top] at htop
    omega
  rw [he] at hn
  rw [finrank_bot] at hk
  obtain rfl := Nat.eq_zero_of_le_zero hn
  obtain rfl := Nat.eq_zero_of_le_zero hk
  have hl := lower m hd.slices
  have hr : m = rk T := by
    have := (LinearMap.ker T).finrank_quotient_add_finrank
    have := T.finrank_range_add_finrank_ker
    unfold rk at *
    omega
  exact ⟨hr ▸ hd,lower⟩

/-- Cast a bound by the quotient dimension into the real-valued codimension
used for the finite averages. -/
private theorem real_codim (L : Submodule F U) (h : m ≤ finrank F (U ⧸ L)) :
    (m : ℝ) ≤ (finrank F U : ℝ) - finrank F L := by
  rw [le_sub_iff_add_le]
  exact_mod_cast (Nat.add_le_add_right h _).trans_eq L.finrank_quotient_add_finrank

variable [Fintype F] [Fintype U] [Fintype V]

/-- Proposition 4.1. The same law, chosen before any costs, takes values
in actual decompositions with contraction witnesses. The tilted ranks are
the conditional means on the uniform vanishing pairs. -/
theorem balanced_admissible (T : U →ₗ[F] V →ₗ[F] W) :
    ∃ D : Law (ContractionSlices T),
      D.mean (fun d => d.m) ≤ tiltedRank T.flip ∧
      D.mean (fun d => d.n) ≤ tiltedRank T ∧
      D.mean (fun d => d.k) ≤ tiltedRank T ∧
      tiltedRank T.flip ≤ arank T ∧ tiltedRank T ≤ arank T := by
  obtain ⟨D,hD,hx,hy,hz⟩ := balanced T
  have hd : ∀ i : D.I, ∃ d : ContractionSlices T,
      (d.m : ℝ) ≤ (finrank F U : ℝ) - finrank F (D.out i).1 ∧
      (d.n : ℝ) ≤ (finrank F V : ℝ) - finrank F (D.out i).2.1 ∧
      (d.k : ℝ) ≤ finrank F (D.out i).2.2 := by
    intro i
    obtain ⟨_,_,_,⟨d,rfl,rfl,rfl⟩,hm,hn,hk⟩ :=
      admissible_of_subspaces T _ _ _ (hD i).1
    exact ⟨d,real_codim _ hm,real_codim _ hn,by exact_mod_cast hk⟩
  choose d hm hn hk using hd
  let E : Law (ContractionSlices T) := {
    I := D.I, p := D.p, pos := D.pos, norm := D.norm, out := d }
  refine ⟨E,?_,?_,?_,(tilted_le T.flip).trans_eq (arank_flip T), tilted_le T⟩
  · exact le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hm i) (D.pos i))) hx
  · exact le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hn i) (D.pos i))) hy
  · exact le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hk i) (D.pos i))) hz

/-- The nonnegative-price conclusion of Proposition 4.1. -/
theorem admissible_bound_weighted (T : U →ₗ[F] V →ₗ[F] W) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ m n k : ℕ, Admissible T m n k ∧
      a*m + b*n + c*k ≤ (a+b+c)*arank T := by
  obtain ⟨m,n,k,h,hcost⟩ := slice_bound_weighted T a b c ha hb hc
  obtain ⟨i,j,l,hd,hi,hj,hl⟩ := h.to_admissible
  refine ⟨i,j,l,hd,le_trans ?_ hcost⟩
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) ha)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hb))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) hc)

end
end ThreeSlices
