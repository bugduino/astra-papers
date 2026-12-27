import Agreement.KernelCount
import Agreement.Weights

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical

variable {F V Y : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup Y] [Module F Y] {n w : ℕ}

theorem dim_preimage (L : V →ₗ[F] Y) (S : Submodule F Y) [FiniteDimensional F S] :
    finrank F (S.comap L) ≤ finrank F (LinearMap.ker L) + finrank F S := by
  let U := S.comap L
  let M := L.domRestrict U
  have hr : LinearMap.range M ≤ S := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have hk : (LinearMap.ker M).map U.subtype ≤ LinearMap.ker L := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have h := Submodule.finrank_mono hk
  rw [Submodule.finrank_map_subtype_eq] at h
  change finrank F U ≤ _
  rw [← M.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add h (Submodule.finrank_mono hr)

theorem left_nullity (A : Mat F n) :
    finrank F (LinearMap.ker (LinearMap.mulLeft F A)) ≤ n * nullity A := by
  let K := LinearMap.ker (Matrix.toLin' A)
  let U := LinearMap.ker (LinearMap.mulLeft F A)
  have hz (x : U) (v : Col F n) : Matrix.toLin' x.val v ∈ K := by
    have h : A * x.val = 0 := x.property
    change ((Matrix.toLin' A).comp (Matrix.toLin' x.val)) v = 0
    rw [← Matrix.toLin'_mul,h,map_zero,LinearMap.zero_apply]
  let M : U →ₗ[F] (Col F n →ₗ[F] K) :=
    { toFun := fun x => (Matrix.toLin' x.val).codRestrict K (hz x)
      map_add' := by
        intro x y
        ext v
        simp
      map_smul' := by
        intro a x
        ext v
        simp }
  have inj : Function.Injective M := by
    intro x y he
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (DFunLike.congr_fun he v)
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_linearMap,dimCol] at this
  exact this

theorem affine_count [Fintype F] [Fintype V] (S : Submodule F V) (t : Finset V)
    (diff : ∀ x ∈ t, ∀ y ∈ t, x-y ∈ S) :
    t.card ≤ (Fintype.card F)^finrank F S := by
  rcases t.eq_empty_or_nonempty with h|⟨y,hy⟩
  · simp [h]
  let m : t → S := fun x => ⟨x.val-y, diff _ x.property _ hy⟩
  have hi : Function.Injective m := by
    intro x z he
    exact Subtype.ext (sub_left_inj.mp (show x.val-y = z.val-y from congrArg Subtype.val he))
  have := Nat.card_le_card_of_injective m hi
  rw [Module.natCard_eq_pow_finrank (K := F) (V := S), Nat.card_eq_fintype_card,
    Fintype.card_coe, Nat.card_eq_fintype_card] at this
  exact this

/-- All functions in this structure may be nonlinear and are unrestricted.
The output vectors cannot change with the input. -/
structure Predictor (F Y : Type) [Field F] [AddCommGroup Y] [Module F Y] (n w : ℕ) where
  left : Mat F n → Y
  right : Mat F n → Y
  f : Fin w → Mat F n → F
  g : Fin w → Mat F n → F
  C : Fin w → Y

namespace Predictor

variable (P : Predictor F Y n w) (π : Mat F n →ₗ[F] Y)

def eval (A X : Mat F n) : Y :=
  P.left A + P.right X + ∑ i, (P.f i A * P.g i X) • P.C i

def hit (A X : Mat F n) := P.eval A X = π (A*X)

def corrections := Submodule.span F (Set.range P.C)

theorem small : finrank F P.corrections ≤ w := by
  simpa only [Fintype.card_fin] using (finrank_range_le_card (R := F) P.C)

theorem residual {A B X : Mat F n} (ha : P.hit π A X) (hb : P.hit π B X) :
    π ((A-B)*X) - (P.left A - P.left B) ∈ P.corrections := by
  unfold hit eval at ha hb
  rw [sub_mul,map_sub,← ha,← hb]
  have h (D : Mat F n) : ∑ i, (P.f i D * P.g i X) • P.C i ∈ P.corrections :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  convert P.corrections.sub_mem (h A) (h B) using 1
  abel

theorem common_count [Fintype F] [FiniteDimensional F Y] (A B : Mat F n)
    (t : Finset (Mat F n)) (ht : ∀ X ∈ t, P.hit π A X ∧ P.hit π B X) :
    t.card ≤ (Fintype.card F)^(n * nullity (A-B) + finrank F (LinearMap.ker π) + w) := by
  let L := LinearMap.mulLeft F (A-B)
  let T := P.corrections.comap π
  have h : ∀ x ∈ t, ∀ y ∈ t, x-y ∈ T.comap L := by
    intro x hx y hy
    obtain ⟨xa,xb⟩ := ht x hx
    obtain ⟨ya,yb⟩ := ht y hy
    change π ((A-B)*(x-y)) ∈ P.corrections
    rw [mul_sub,map_sub]
    simpa only [sub_sub_sub_cancel_right] using
      P.corrections.sub_mem (P.residual π xa xb) (P.residual π ya yb)
  refine (affine_count _ _ h).trans (Nat.pow_le_pow_right (Fintype.card_pos) ?_)
  rw [add_assoc]
  exact (dim_preimage L T).trans (Nat.add_le_add (left_nullity (A-B))
    ((dim_preimage π _).trans (Nat.add_le_add_left P.small _)))

end Predictor
end
end Agreement
