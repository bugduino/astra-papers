import Blocks
import Joint

/-! Block normal form with unused directions. The coordinate maps on the
two inputs are onto, while the coefficient vectors embed in the target. -/

namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical

variable {F U V W : Type} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Equivalently, choose bases adapted to the two kernels and the image
of the final embedding and ignore the unused coordinates. -/
def BlockForm (T : U →ₗ[F] V →ₗ[F] W) (d k : ℕ) : Prop :=
  ∃ (p : U →ₗ[F] (Fin d → F)) (q : V →ₗ[F] (Fin d × Fin k → F))
    (r : (Fin d × Fin k → F) →ₗ[F] W),
    Function.Surjective p ∧ Function.Surjective q ∧ Function.Injective r ∧
    ∀ u v, T u v = r (fun i => p u i.1 * q v i)

variable {T : U →ₗ[F] V →ₗ[F] W} {d k : ℕ}

namespace BlockForm

/-- A sum of vectors from independent subspaces can vanish only termwise. -/
private theorem independent_zero {R : Fin d → Submodule F W}
    (h : iSupIndep R) (y : ∀ i, R i) (hs : ∑ i, (y i : W) = 0) (i : Fin d) : y i = 0 := by
  apply Subtype.ext
  apply Submodule.disjoint_def.mp (h i) _ (y i).property
  have he := sum_erase_add _ (fun j => (y j : W)) (mem_univ i)
  rw [hs] at he
  dsimp only at he
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro j hj
  exact (le_iSup₂ (f := fun l (_ : l ≠ i) => R l) j (mem_erase.mp hj).1) (y j).property

/-- Choose coordinates separately in each image space. The row condition
provides arbitrary inputs to the blocks, and the column condition embeds
the direct sum into the common target. -/
theorem of_basis [FiniteDimensional F W]
    (A : Basis (Fin d) F (LinearMap.range T)) (hr : ∀ i, rk (A i).val = k)
    (hi : iSupIndep (fun i => LinearMap.range (A i).val))
    (hs : Function.Surjective (fun v => fun i => (A i).val.rangeRestrict v)) :
    BlockForm T d k := by
  let R := fun i => LinearMap.range (A i).val
  let e : ∀ i, R i ≃ₗ[F] (Fin k → F) := fun i =>
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin]; exact hr i)
  let p := A.equivFun.toLinearMap.comp T.rangeRestrict
  let q : V →ₗ[F] (Fin d × Fin k → F) :=
    LinearMap.pi fun i => (LinearMap.proj i.2).comp
      ((e i.1).toLinearMap.comp (A i.1).val.rangeRestrict)
  let sectionMap : Fin d → (Fin d × Fin k → F) →ₗ[F] (Fin k → F) :=
    fun i => LinearMap.pi fun j => LinearMap.proj (i,j)
  let r : (Fin d × Fin k → F) →ₗ[F] W := ∑ i,
    (R i).subtype.comp ((e i).symm.toLinearMap.comp (sectionMap i))
  refine ⟨p,q,r,?_,?_,?_,?_⟩
  · exact A.equivFun.surjective.comp (LinearMap.range_eq_top.mp T.range_rangeRestrict)
  · intro z
    obtain ⟨v,hv⟩ := hs (fun i => (e i).symm (sectionMap i z))
    refine ⟨v,?_⟩
    funext ⟨i,j⟩
    change e i ((A i).val.rangeRestrict v) j = _
    rw [show (A i).val.rangeRestrict v = (e i).symm (sectionMap i z) from congrFun hv i,
      LinearEquiv.apply_symm_apply]
    rfl
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    unfold r at hz
    rw [LinearMap.sum_apply] at hz
    funext ⟨i,j⟩
    have he := independent_zero hi (fun l => (e l).symm (sectionMap l z)) hz i
    have h0 := congrArg (e i) he
    rw [LinearEquiv.apply_symm_apply, map_zero] at h0
    exact congrFun h0 j
  · intro u v
    have he := congrArg (fun B : LinearMap.range T => B.val v) (A.sum_equivFun (T.rangeRestrict u))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, LinearMap.sum_apply,
      LinearMap.smul_apply] at he
    unfold r
    rw [LinearMap.sum_apply, ← show (∑ i, p u i • (A i).val v) = T u v from he]
    apply sum_congr rfl
    intro i _
    have hq : sectionMap i (fun l => p u l.1 * q v l) =
        p u i • e i ((A i).val.rangeRestrict v) := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hq, map_smul,
      LinearEquiv.symm_apply_apply]
    rfl

/-- Surjective precomposition and injective postcomposition preserve rank. -/
private theorem coord_rank (p : U →ₗ[F] (Fin d → F)) (q : V →ₗ[F] (Fin d × Fin k → F))
    (r : (Fin d × Fin k → F) →ₗ[F] W) (hq : Function.Surjective q)
    (hr : Function.Injective r) (he : ∀ u v, T u v = r (fun i => p u i.1 * q v i))
    (u : U) : rk (T u) = k * (active (p u)).card := by
  let B := blockMap F d k (p u)
  have he' : T u = r.comp (B.comp q) := LinearMap.ext (he u)
  rw [he', ← blockMap_rank, rk, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hq)]
  exact (Submodule.equivMapOfInjective r hr (LinearMap.range B)).finrank_eq.symm

/-- The nonzero coordinates give the same cost obstruction even when
some input or output directions are unused. -/
theorem lower [Fintype F] [FiniteDimensional F U] [FiniteDimensional F V]
    [FiniteDimensional F W] (h : BlockForm T d k)
    (L : Submodule F U) (Y : Submodule F V) (P : Submodule F W)
    (hP : ∀ u ∈ L, Y.map (T u) ≤ P) :
    k*d ≤ k * finrank F (U ⧸ L) + finrank F (V ⧸ Y) + finrank F P := by
  obtain ⟨p,q,r,hp,hq,hr,he⟩ := h
  obtain ⟨_,⟨u,hu,rfl⟩,hs⟩ := exists_active (L.map p)
  have hc := rk_le_of_map_le p L (L.map p) le_rfl
  rw [rk, LinearMap.range_eq_top.mpr hp, finrank_top, finrank_pi, Fintype.card_fin] at hc
  have hh := Nat.mul_le_mul_left k hc
  rw [Nat.mul_add] at hh
  have hd := rk_le_of_map_le _ _ _ (hP u hu)
  rw [coord_rank p q r hq hr he] at hd
  rw [add_assoc]
  exact hh.trans (Nat.add_le_add_left ((Nat.mul_le_mul_left k hs).trans hd) _)

/-- A surjective linear map sends the uniform law to the uniform law.
Average a random translate in the source and interchange the two sums. -/
private theorem uniform [Fintype U] [Fintype V] (p : U →ₗ[F] V)
    (hp : Function.Surjective p) (f : V → ℝ) :
    av (fun u => f (p u)) = av f := by
  have hs (v : V) : av (fun u => f (p u + v)) = av (fun u => f (p u)) := by
    obtain ⟨a,rfl⟩ := hp v
    simpa only [map_add] using av_shift (fun u => f (p u)) a
  have h : (av fun v => av fun u => f (p u + v)) =
      (av fun u => av fun v => f (p u + v)) := by
    unfold av
    simp only [← sum_div]
    rw [sum_comm, div_right_comm]
  simp_rw [hs, fun u v => add_comm (p u) v, av_shift f] at h
  simpa only [av_const] using h

/-- Every binary block form attains the normalized generating function
at all parameters, including zero and one. -/
theorem moment [Fintype F] [Fintype U] [FiniteDimensional F V]
    (h : BlockForm T d k) (hF : Fintype.card F = 2) (hk : 0 < k) (x : ℝ) :
    gen T ⊤ ⊥ ((k:ℝ)⁻¹) x = hh x ^ (d:ℝ) := by
  obtain ⟨p,q,r,hp,hq,hr,he⟩ := h
  have hk' : (k : ℝ) ≠ 0 := by positivity
  unfold gen weight
  simp only [hit_full, coord_rank p q r hq hr he, Nat.cast_mul,
    inv_mul_cancel_left₀ hk', Real.rpow_natCast]
  rw [uniform p hp (fun v => x ^ (active v).card), av, sum_active_binary hF,
    Fintype.card_fun, Fintype.card_fin, hF, Nat.cast_pow, Nat.cast_ofNat, hh, div_pow]

/-- For the reverse implication, each basic matrix has just one
nonzero block. The other columns vanish in that block. -/
private theorem columns (A : Fin d → V →ₗ[F] W) (q : V →ₗ[F] (Fin d × Fin k → F))
    (r : (Fin d × Fin k → F) →ₗ[F] W) (hr : Function.Injective r)
    (he : ∀ i v, A i v = r (fun l => if l.1 = i then q v l else 0)) :
    iSupIndep (fun i => LinearMap.range (A i)) := by
  intro i
  let row : (Fin d × Fin k → F) →ₗ[F] (Fin k → F) :=
    LinearMap.pi fun j => LinearMap.proj (i,j)
  have hsub : (⨆ j, ⨆ _ : j ≠ i, LinearMap.range (A j)) ≤ (LinearMap.ker row).map r := by
    apply iSup₂_le
    rintro j hj _ ⟨v,rfl⟩
    refine ⟨_,LinearMap.mem_ker.mpr ?_,(he j v).symm⟩
    funext l
    exact if_neg (Ne.symm hj)
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨v,rfl⟩ hv
  obtain ⟨z,hz,hz'⟩ := hsub hv
  rw [he] at hz' ⊢
  have hez := hr hz'
  have he0 : z = 0 := by
    funext ⟨j,l⟩
    by_cases hj : j = i
    · subst j
      exact congrFun (LinearMap.mem_ker.mp hz) l
    · rw [hez]
      exact if_neg hj
  rw [← hez, he0, map_zero]

/-- Independent assignments in the row spaces can be realized by splicing
the requested input coordinates from the different blocks. -/
private theorem rows (A : Fin d → V →ₗ[F] W) (q : V →ₗ[F] (Fin d × Fin k → F))
    (r : (Fin d × Fin k → F) →ₗ[F] W) (hq : Function.Surjective q)
    (he : ∀ i v, A i v = r (fun l => if l.1 = i then q v l else 0)) :
    Function.Surjective (fun v => fun i => (A i).rangeRestrict v) := by
  intro y
  choose v hv using fun i => (y i).property
  obtain ⟨v',hv'⟩ := hq (fun l => q (v l.1) l)
  refine ⟨v',?_⟩
  funext i
  apply Subtype.ext
  change A i v' = (y i).val
  rw [← hv, he, he, hv']
  apply congrArg r
  funext l
  split_ifs with h
  · dsimp only
    rw [h]
  · rfl

/-- Conversely the individual block projectors give just such a basis. -/
theorem basis (h : BlockForm T d k) (hk : 0 < k) :
    ∃ A : Basis (Fin d) F (LinearMap.range T), (∀ i, rk (A i).val = k) ∧
      iSupIndep (fun i => LinearMap.range (A i).val) ∧
      Function.Surjective (fun v => fun i => (A i).val.rangeRestrict v) := by
  obtain ⟨p,q,r,hp,hq,hr,he⟩ := h
  let G := ((blockMap F d k).compl₂ q).compr₂ r
  have hg (x : Fin d → F) (v : V) : G x v = r (fun l => x l.1 * q v l) := rfl
  have hi : Function.Injective G := by
    obtain ⟨v,hv⟩ := hq (fun _ => 1)
    intro x y heq
    funext i
    have hz := LinearMap.congr_fun heq v
    rw [hg,hg,hv] at hz
    simpa using congrFun (hr hz) (i,⟨0,hk⟩)
  have hs : LinearMap.range G = LinearMap.range T := by
    have he' : T = G.comp p := LinearMap.ext (fun u => LinearMap.ext (he u))
    rw [he',LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp)]
  let E := (LinearEquiv.ofInjective G hi).trans (LinearEquiv.ofEq _ _ hs)
  let A := (Pi.basisFun F (Fin d)).map E
  have ha (i : Fin d) : (A i).val = G (Pi.single i 1) := by
    unfold A
    rw [Basis.map_apply, Pi.basisFun_apply]
    rfl
  have hb (i : Fin d) (v : V) :
      (A i).val v = r (fun l => if l.1 = i then q v l else 0) := by
    rw [ha,hg]
    simp [Pi.single_apply,ite_mul]
  refine ⟨A,?_,columns (fun i => (A i).val) q r hr hb,rows (fun i => (A i).val) q r hq hb⟩
  intro i
  have ha' : active (Pi.single i (1 : F)) = {i} := by
    ext j
    by_cases hj : j = i <;> simp [hj,Pi.single_apply]
  rw [ha, coord_rank (T := G) LinearMap.id q r hq hr hg, LinearMap.id_apply, ha',
    card_singleton, mul_one]

theorem dim (h : BlockForm T d k) (hk : 0 < k) : rk T = d := by
  obtain ⟨A,_⟩ := h.basis hk
  exact (finrank_eq_card_basis A).trans (Fintype.card_fin _)

end BlockForm
end
end ThreeSlices
