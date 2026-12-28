import Geometry

/-!
# Passing from first inputs to their image space

The zero fiber is the kernel. Every other fiber is a translate of it.
The cost bound for a matrix subspace follows by pulling it back to the
first input and cancelling the codimension of that pullback.
-/

namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical

variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]

/-- A choice of one preimage per matrix identifies the preimage of a rank
stratum with the product of that stratum and the kernel. -/
private def rankFiberEquiv (T : U →ₗ[F] V →ₗ[F] W) (k : ℕ) :
    {u : U // rk (T u) = k} ≃ {A : LinearMap.range T // rk A.val = k} × LinearMap.ker T := by
  choose s hs using (fun A : LinearMap.range T => LinearMap.mem_range.mp A.property)
  refine {
    toFun := fun u => (⟨T.rangeRestrict u.val, u.property⟩,
      ⟨u.val - s (T.rangeRestrict u.val), ?_⟩)
    invFun := fun p => ⟨s p.1.val + p.2.val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [LinearMap.mem_ker, map_sub, hs]
    exact sub_self _
  · rw [map_add, hs, LinearMap.mem_ker.mp p.2.property, add_zero]
    exact p.1.property
  · intro u
    apply Subtype.ext
    exact add_sub_cancel _ _
  · intro p
    have h : T.rangeRestrict (s p.1.val + p.2.val) = p.1.val := by
      apply Subtype.ext
      change T _ = _
      rw [map_add, hs, LinearMap.mem_ker.mp p.2.property, add_zero]
    apply Prod.ext
    · exact Subtype.ext h
    · apply Subtype.ext
      change s p.1.val + p.2.val - s (T.rangeRestrict (s p.1.val + p.2.val)) = p.2.val
      rw [h,add_sub_cancel_left]

variable [FiniteDimensional F V]

private theorem matrix_rank_zero (A : V →ₗ[F] W) : rk A = 0 ↔ A = 0 := by
  rw [rk, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

theorem fiber_card_eq [Fintype U] (T : U →ₗ[F] V →ₗ[F] W) (d k : ℕ)
    (h : ((univ.filter fun u => rk (T u) = k).card : ℝ) =
      (d:ℝ) * ((univ.filter fun u => rk (T u) = 0).card : ℝ)) :
    Nat.card {A : LinearMap.range T // rk A.val = k} = d := by
  have he := Nat.card_congr (rankFiberEquiv T k)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card (α := LinearMap.ker T)] at he
  have hzero : (univ.filter fun u => rk (T u) = 0).card = Fintype.card (LinearMap.ker T) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun u =>
      (matrix_rank_zero (T u)).trans LinearMap.mem_ker.symm)
  rw [he,hzero] at h
  exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := LinearMap.ker T)) (by exact_mod_cast h)

variable [FiniteDimensional F U]

theorem zero_full [Fintype F] [Fintype U] (T : U →ₗ[F] V →ₗ[F] W)
    (hq : Fintype.card F = 2) :
    av (fun u => if rk (T u) = 0 then (1:ℝ) else 0) = (1/2:ℝ)^(rk T:ℝ) := by
  unfold av
  simp_rw [matrix_rank_zero]
  change vol T / Fintype.card U = _
  have h := cardinal T
  rw [hq,Nat.cast_ofNat] at h
  rw [Real.rpow_natCast, div_pow, one_pow, ← h, ← div_div, div_self (vol_pos T).ne']

variable [FiniteDimensional F W]

/-- The subspace N costs no more than its vanishing restriction. The
first price is one and both other prices are 1/k. -/
theorem subspace_lower (T : U →ₗ[F] V →ₗ[F] W) (k : ℕ) (hk : 0 < k)
    (f : Floor T ⊤ ⊥ 1 ((k:ℝ)⁻¹) ((k:ℝ)⁻¹) (rk T : ℝ)) :
    ∀ N : Submodule F (V →ₗ[F] W), N ≤ LinearMap.range T →
      ∀ (X : Submodule F V) (P : Submodule F W), (∀ A ∈ N, X.map A ≤ P) →
        k * finrank F N ≤ finrank F (V ⧸ X) + finrank F P := by
  intro N hN X P h
  have hf := f (N.comap T) X P le_top bot_le (fun u hu => h (T u) hu)
  have he : rk T = finrank F N + finrank F (U ⧸ N.comap T) := by
    have hr := hit_eq T ⊤ N
    rw [Submodule.map_top, sup_eq_right.mpr hN] at hr
    have hd := hit_add T ⊤ N
    rw [top_inf_eq,finrank_top] at hd
    have hq := (N.comap T).finrank_quotient_add_finrank
    unfold rk
    omega
  have hx : (finrank F V:ℝ) - finrank F X = finrank F (V ⧸ X) := by
    apply sub_eq_iff_eq_add.mpr
    exact_mod_cast X.finrank_quotient_add_finrank.symm
  rw [he, Nat.cast_add, one_mul, finrank_top, hx, finrank_bot, Nat.cast_zero, sub_zero,
    add_assoc, ← mul_add, inv_mul_eq_div] at hf
  have hl := (le_div_iff₀ (Nat.cast_pos.mpr hk : (0:ℝ) < k)).mp
    (show (finrank F N:ℝ) ≤ (finrank F (V ⧸ X) + (finrank F P:ℝ)) / k by linarith only [hf])
  rw [mul_comm] at hl
  exact_mod_cast hl

end
end ThreeSlices
