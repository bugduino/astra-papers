import Agreement.Frames
import Agreement.Projection

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W] {n r t : ℕ}

def mapsInto (U : Submodule F V) (T : Submodule F W) : Submodule F (V →ₗ[F] W) where
  carrier := {f | ∀ x ∈ U, f x ∈ T}
  add_mem' ha hb x hx := T.add_mem (ha x hx) (hb x hx)
  zero_mem' _ _ := T.zero_mem
  smul_mem' a _ ha x hx := T.smul_mem a (ha x hx)

theorem mapsInto_dim (U : Submodule F V) (T : Submodule F W) :
    finrank F (mapsInto U T) ≤
      finrank F U * finrank F T + (finrank F V - finrank F U) * finrank F W := by
  let L : (mapsInto U T) →ₗ[F] (U →ₗ[F] T) :=
    { toFun := fun f => (f.val.domRestrict U).codRestrict T (fun x => f.property x x.property)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let K := LinearMap.ker L
  have vanish (f : K) : U ≤ LinearMap.ker f.val.val := by
    intro x hx
    have e : L f.val = 0 := f.property
    exact congrArg Subtype.val (DFunLike.congr_fun e (⟨x,hx⟩ : U))
  let D : K →ₗ[F] ((V ⧸ U) →ₗ[F] W) :=
    { toFun := fun f => U.liftQ f.val.val (vanish f)
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro x
        obtain ⟨y,rfl⟩ := U.mkQ_surjective x
        rfl
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro x
        obtain ⟨y,rfl⟩ := U.mkQ_surjective x
        rfl }
  have inj : Function.Injective D := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun h (U.mkQ x)
  have he := U.finrank_quotient_add_finrank
  have hk := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_linearMap,show finrank F (V ⧸ U) = finrank F V - finrank F U by omega] at hk
  have hr := (LinearMap.range L).finrank_le
  rw [finrank_linearMap] at hr
  rw [← L.finrank_range_add_finrank_ker]
  exact Nat.add_le_add hr hk

variable [Fintype F]

theorem mapsInto_count [Fintype (V →ₗ[F] W)] (U : Submodule F V) (T : Submodule F W) :
    #{f : V →ₗ[F] W | U ≤ T.comap f} ≤
      Fintype.card F ^ (finrank F U * finrank F T + (finrank F V - finrank F U) * finrank F W) := by
  let R := mapsInto U T
  have e : #{f : V →ₗ[F] W | U ≤ T.comap f} = Nat.card R := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    apply congrArg Finset.card
    ext f
    simp only [mem_filter,mem_univ,true_and]
    rfl
  rw [e,Module.natCard_eq_pow_finrank (K:=F),Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_right (Fintype.card_pos) (mapsInto_dim U T)

abbrev Arrows (F : Type) [Field F] (r n : ℕ) := Col F r →ₗ[F] Col F n

/-- Count maps giving a large inverse image of a prescribed subspace.
The argument double counts ordered independent tuples in that inverse image. -/
theorem inverse_count [Fintype (Arrows F r n)] (T : Submodule F (Col F n)) :
    #{C : Arrows F r n | t ≤ finrank F (T.comap C)} * (Fintype.card F)^(t*t)
      ≤ 4 * (Fintype.card F)^(r*t + t*finrank F T + (r-t)*n) := by
  let q := Fintype.card F
  let S := univ.filter (fun C : Arrows F r n => t ≤ finrank F (T.comap C))
  let rel (C : Arrows F r n) (v : Fin t → Col F r) :=
    LinearIndependent F v ∧ Submodule.span F (Set.range v) ≤ T.comap C
  have lower (C : Arrows F r n) (h : C ∈ S) :
      q^(t*t) ≤ 4 * #{v | rel C v} := by
    let U := T.comap C
    have he : t ≤ finrank F U := (mem_filter.mp h).2
    have e := frames he
    refine le_trans (Nat.pow_le_pow_right (show 0 < q from Fintype.card_pos)
      (Nat.mul_le_mul_right t he)) (e.trans (Nat.mul_le_mul_left 4 ?_))
    let g : {v : Fin t → U // LinearIndependent F v} → {v // rel C v} :=
      fun w => ⟨U.subtype ∘ w.val, w.property.map' U.subtype U.ker_subtype,by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact (w.val i).property⟩
    have inj : Function.Injective g := by
      intro x y he'
      apply Subtype.ext
      funext i
      exact Subtype.ext (congrFun (congrArg Subtype.val he') i)
    have hle := Nat.card_le_card_of_injective g inj
    rwa [Nat.card_eq_fintype_card (α := {v // rel C v}),Fintype.card_subtype] at hle
  have upper (v : Fin t → Col F r) :
      #{C ∈ S | rel C v} ≤ q^(t*finrank F T + (r-t)*n) := by
    by_cases h : LinearIndependent F v
    · have h' := mapsInto_count (Submodule.span F (Set.range v)) T
      rw [finrank_span_eq_card h,Fintype.card_fin,dimCol,dimCol] at h'
      exact (card_le_card fun C hc => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2.2⟩).trans h'
    · simp [rel,h]
  calc
    _ = ∑ _C ∈ S, q^(t*t) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ C ∈ S, 4 * ∑ v, if rel C v then (1:ℕ) else 0 := by
      apply sum_le_sum
      intro C hc
      rw [sum_boole,Nat.cast_id]
      exact lower C hc
    _ = 4 * ∑ v, ∑ C ∈ S, if rel C v then (1:ℕ) else 0 := by rw [← mul_sum,sum_comm]
    _ ≤ 4 * ∑ _v : Fin t → Col F r, q^(t*finrank F T + (r-t)*n) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro v _
      rw [sum_boole,Nat.cast_id]
      exact upper v
    _ = _ := by
      simp only [sum_const,card_univ,smul_eq_mul,Col,Fintype.card_fun,Fintype.card_fin]
      rw [← pow_mul,← pow_add,add_assoc]
end
end Agreement
