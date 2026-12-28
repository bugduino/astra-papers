import ThreeSlices
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The binary block examples in §3. Here the output is the space of
coefficient vectors of linear forms in the third input. -/

namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical

local notation "𝔹" => ZMod 2

/-- Each scalar controls its own block of `k` coordinates. -/
def blockMap (F : Type) [Field F] (d k : ℕ) :
    (Fin d → F) →ₗ[F] (Fin d × Fin k → F) →ₗ[F] (Fin d × Fin k → F) :=
  LinearMap.mk₂ F (fun u v i => u i.1 * v i)
    (by intros; ext; simp [add_mul])
    (by intros; ext; simp [mul_assoc])
    (by intros; ext; simp [mul_add])
    (by intros; ext; simp [mul_left_comm])

@[simp] theorem blockMap_apply {F : Type} [Field F] {d k : ℕ}
    (u : Fin d → F) (v : Fin d × Fin k → F) (i : Fin d × Fin k) :
    blockMap F d k u v i = u i.1 * v i := rfl

/-- The concrete binary example. -/
def blocks (d k : ℕ) := blockMap 𝔹 d k

@[simp] theorem blocks_apply {d k : ℕ} (u : Fin d → 𝔹) (v : Fin d × Fin k → 𝔹)
    (i : Fin d × Fin k) : blocks d k u v i = u i.1 * v i := rfl

/-- The coefficient-vector convention gives precisely the displayed trilinear
block form after the standard identification with the dual. -/
theorem blocks_form (d k : ℕ) :
    ∃ e : (Fin d × Fin k → 𝔹) ≃ₗ[𝔹] Dual 𝔹 (Fin d × Fin k → 𝔹),
    ∀ u v w, e (blocks d k u v) w =
      ∑ i, u i * ∑ j, v (i,j) * w (i,j) := by
  refine ⟨(Pi.basisFun 𝔹 (Fin d × Fin k)).dualBasis.equivFun.symm,?_⟩
  intro u v w
  rw [Basis.equivFun_symm_apply, LinearMap.sum_apply, Fintype.sum_prod_type]
  simp [mul_sum, mul_assoc]

def active {F : Type} [Field F] {d : ℕ} (u : Fin d → F) : Finset (Fin d) := univ.filter (fun i => u i ≠ 0)

@[simp] theorem mem_active {F : Type} [Field F] {d : ℕ} {u : Fin d → F} {i : Fin d} :
    i ∈ active u ↔ u i ≠ 0 := by simp [active]

/-- On the active blocks the diagonal map is invertible, and outside them it vanishes. -/
theorem blockMap_rank {F : Type} [Field F] {d : ℕ} (k : ℕ) (u : Fin d → F) :
    rk (blockMap F d k u) = k * (active u).card := by
  let A := blockMap F d k u
  let f : LinearMap.range A →ₗ[F] (↥(active u) × Fin k → F) :=
    { toFun := fun y i => y.val (i.1.val, i.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro y hy
      apply Subtype.ext
      funext ⟨i,j⟩
      by_cases hi : i ∈ active u
      · exact congrFun hy (⟨i,hi⟩,j)
      · obtain ⟨v,hv⟩ := y.property
        change y.val (i,j) = 0
        rw [← hv]
        simp [A, not_not.mp (mt mem_active.mpr hi)]
    · intro z
      let v : Fin d × Fin k → F := fun p =>
        if h : p.1 ∈ active u then (u p.1)⁻¹ * z (⟨p.1,h⟩,p.2) else 0
      refine ⟨⟨A v, v, rfl⟩, ?_⟩
      funext ⟨i,j⟩
      change u i.val * v (i.val,j) = z (i,j)
      simp [v, i.property, ← mul_assoc, mem_active.mp i.property]
  unfold rk
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, finrank_pi]
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]

/-- For a vector with maximal support in `L`, restriction to that support is injective
on `L`. Otherwise we could add a nonzero vector with disjoint support. -/
theorem exists_active {F : Type} [Field F] [Fintype F] {d : ℕ} (L : Submodule F (Fin d → F)) :
    ∃ u ∈ L, finrank F L ≤ (active u).card := by
  obtain ⟨x, _, hx⟩ := exists_max_image univ (fun u : L => (active u.val).card) univ_nonempty
  let f : L →ₗ[F] (↥(active x.val) → F) :=
    { toFun := fun y i => y.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have hs : active x.val ⊆ active (x+y).val := by
      intro i hi
      have hz : y.val i = 0 := congrFun hy ⟨i,hi⟩
      change i ∈ active (x.val + y.val)
      simpa [hz] using hi
    have he := eq_of_subset_of_card_le hs (hx (x+y) (mem_univ _))
    apply Subtype.ext
    funext i
    change y.val i = 0
    by_cases hi : i ∈ active x.val
    · exact congrFun hy ⟨i,hi⟩
    · have hxy : i ∉ active (x+y).val := by rw [← he]; exact hi
      change i ∉ active (x.val + y.val) at hxy
      simpa [not_not.mp (mt mem_active.mpr hi)] using hxy
  refine ⟨x.val,x.property,?_⟩
  simpa only [finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hf

theorem blocks_rank {d : ℕ} (k : ℕ) (u : Fin d → 𝔹) :
    rk (blocks d k u) = k * (active u).card := blockMap_rank k u

/-- Restricting the input and quotienting the output can only kill a matrix
of rank at most the sum of the two dimension losses. -/
theorem rk_le_of_map_le {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F V] [FiniteDimensional F W]
    (A : V →ₗ[F] W) (Y : Submodule F V) (P : Submodule F W) (h : Y.map A ≤ P) :
    rk A ≤ finrank F (V ⧸ Y) + finrank F P := by
  have he := hit_eq A Y ⊥
  have ha := hit_add A Y ⊥
  rw [bot_sup_eq, finrank_bot, zero_add] at he
  rw [Submodule.comap_bot] at ha
  have hb := Submodule.finrank_mono (show Y ⊓ LinearMap.ker A ≤ LinearMap.ker A from inf_le_right)
  have hc := Submodule.finrank_mono h
  have hd := Y.finrank_quotient_add_finrank
  have hr := A.finrank_range_add_finrank_ker
  unfold rk
  omega

/-- Every vanishing triple for these blocks costs at least `k*d` at prices `(k,1,1)`. -/
theorem blocks_lower {d k : ℕ} (L : Submodule 𝔹 (Fin d → 𝔹))
    (Y P : Submodule 𝔹 (Fin d × Fin k → 𝔹))
    (h : ∀ u ∈ L, Y.map (blocks d k u) ≤ P) :
    k*d ≤ k * finrank 𝔹 ((Fin d → 𝔹) ⧸ L) + finrank 𝔹 ((Fin d × Fin k → 𝔹) ⧸ Y) +
      finrank 𝔹 P := by
  obtain ⟨u, hu, hs⟩ := exists_active L
  have hr := rk_le_of_map_le _ _ _ (h u hu)
  rw [blocks_rank] at hr
  have he := L.finrank_quotient_add_finrank
  rw [finrank_pi, Fintype.card_fin] at he
  have he' := congrArg (k * ·) he
  simp only [Nat.mul_add] at he'
  have := Nat.mul_le_mul_left k hs
  omega

/-- The generating function of the number of active blocks. -/
theorem sum_active_binary {F : Type} [Field F] [Fintype F] (hq : Fintype.card F = 2)
    (d : ℕ) (x : ℝ) :
    ∑ u : Fin d → F, x ^ (active u).card = (1+x)^d := by
  let f : Fin d → F → ℝ := fun _ z => if z ≠ 0 then x else 1
  have hf (i : Fin d) : ∑ z, f i z = 1 + x := by
    have hs : (univ : Finset F) = {0,1} :=
      (eq_univ_of_card _ ((card_pair zero_ne_one).trans hq.symm)).symm
    rw [hs, sum_pair (zero_ne_one' F)]
    simp [f]
  have h := Fintype.prod_sum f
  simp only [hf, prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u _
  rw [active, ← prod_const, prod_filter]

theorem sum_active (d : ℕ) (x : ℝ) :
    ∑ u : Fin d → 𝔹, x ^ (active u).card = (1+x)^d :=
  sum_active_binary (ZMod.card 2) d x

/-- At prices `(k,1,1)`, the normalized moment of the rank is exactly `h(x)^d`. -/
theorem blocks_moment (d k : ℕ) (hk : 0 < k) (x : ℝ) :
    (∑ u, x ^ ((k:ℝ)⁻¹ * (rk (blocks d k u) : ℝ))) /
      (Fintype.card (Fin d → 𝔹):ℝ) = ((1+x)/2)^d := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  simp only [blocks_rank, Nat.cast_mul, inv_mul_cancel_left₀ hk', Real.rpow_natCast,
    sum_active, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    div_pow]

theorem blocks_mass (d k : ℕ) :
    mass (blocks d k) = (Fintype.card (Fin d × Fin k → 𝔹) : ℝ) * (1 + ((2:ℝ)^k)⁻¹)^d := by
  rw [mass, ← sum_active, mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  have h := cardinal (blocks d k u)
  rw [blocks_rank, ZMod.card, Nat.cast_ofNat, pow_mul] at h
  rw [inv_pow, ← div_eq_mul_inv]
  exact (eq_div_iff (by positivity)).mpr h

/-- The exact analytic rank of any number of independent binary blocks. -/
theorem blocks_arank (d k : ℕ) :
    arank (blocks d k) = (d:ℝ) * (1 - Real.log (1 + ((2:ℝ)^k)⁻¹) / Real.log 2) := by
  have hv : (Fintype.card (Fin d × Fin k → 𝔹) : ℝ) ≠ 0 := by positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [arank, blocks_mass, mul_comm _ ((1 + ((2:ℝ)^k)⁻¹)^d), mul_div_mul_right _ _ hv,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  field_simp
  ring

theorem blocks_arank_one (d : ℕ) :
    arank (blocks d 1) = (d:ℝ) * (Real.log (4/3) / Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [blocks_arank, pow_one, show (4/3 : ℝ) = 2/(1 + (2:ℝ)⁻¹) by norm_num,
    Real.log_div (by positivity) (by positivity), sub_div, div_self h2.ne']

/-- The one-block examples rule out any universal coefficient below one in a
bound by a multiple of the sum of the three prices times analytic rank. -/
theorem blocks_constant {C : ℝ}
    (h : ∀ k : ℕ, 0 < k → (k:ℝ) ≤ C * ((k:ℝ)+2) * arank (blocks 1 k)) : 1 ≤ C := by
  have hc : 0 < C := by
    by_contra! hC
    have ha : 0 ≤ arank (blocks 1 1) := by
      rw [blocks_arank_one]
      exact mul_nonneg (by positivity) (div_nonneg (Real.log_nonneg (by norm_num))
        (Real.log_nonneg (by norm_num)))
    have hh := (h 1 one_pos).trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hC (by positivity)) ha)
    norm_num at hh
  by_contra! hC
  have hd : 0 < 1-C := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (2*C / (1-C))
  have hk' : 0 < k := Nat.cast_pos.mp (lt_trans (by positivity) hk)
  have ha : arank (blocks 1 k) ≤ 1 := by
    rw [blocks_arank, Nat.cast_one, one_mul]
    exact sub_le_self _ (div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
      (Real.log_nonneg (by norm_num)))
  have hh := (h k hk').trans (mul_le_of_le_one_right (by positivity) ha)
  linarith [(div_lt_iff₀ hd).mp hk]

/-- For nonempty blocks the matrix space really has dimension `d`. -/
theorem blocks_dim (d k : ℕ) (hk : 0 < k) : rk (blocks d k) = d := by
  have hi : Function.Injective (blocks d k) := by
    intro x y he
    funext i
    have hz := congrArg (fun A => A (fun _ => 1) (i, ⟨0,hk⟩)) he
    simpa using hz
  rw [rk, LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]

/-- The factor `u i` is a contraction. Use the all-ones vector for the second
input and evaluate at the first coordinate in the i-th block. -/
theorem blocks_expansion (d k : ℕ) (hk : 0 < k) :
    ∃ (v : Fin d → Fin d × Fin k → 𝔹)
      (φ : Fin d → Dual 𝔹 (Fin d × Fin k → 𝔹))
      (A : Fin d → (Fin d × Fin k → 𝔹) →ₗ[𝔹] (Fin d × Fin k → 𝔹)),
      ∀ u y, blocks d k u y = ∑ i, φ i (blocks d k u (v i)) • A i y := by
  refine ⟨fun _ _ => 1, fun i => LinearMap.proj (i, ⟨0,hk⟩),
    fun i => blocks d k (Pi.single i 1), ?_⟩
  intro u y
  funext p
  rw [Finset.sum_apply, Fintype.sum_eq_single p.1]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]

end
end ThreeSlices
