import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Rank estimates for a sequence of linear corrections and delayed observations.
All vector spaces in these estimates are over an arbitrary field.
-/

namespace RankDelay
noncomputable section
open Module LinearMap Submodule Finset

section Linear
variable {K E F D V : Type} [Field K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K D] in
theorem restricted (U : Submodule K E) (P : E →ₗ[K] D) :
    finrank K (U.map P) + finrank K (U ⊓ ker P : Submodule K E) = finrank K U := by
  have h := (P.domRestrict U).finrank_range_add_finrank_ker
  rw [range_domRestrict, ← Submodule.finrank_map_subtype_eq U] at h
  have e : (ker (P.domRestrict U)).map U.subtype = U ⊓ ker P := by
    ext x
    rw [Submodule.mem_map, Submodule.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨⟨x,hx⟩, hpx, rfl⟩
  rw [e] at h
  exact h

theorem equal_kernel_dimensions (M : E →ₗ[K] F) (square : finrank K E = finrank K F) :
    finrank K (ker M) = finrank K (ker M.dualMap) := by
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  have h₁ := M.finrank_range_add_finrank_ker
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range M)
  omega

omit [FiniteDimensional K F] in
/-- Adding B A costs at most dim D, and captures both restricted ranks.
No nondegeneracy of a pairing on a subspace is needed. -/
theorem correction (M : E →ₗ[K] F) (A : E →ₗ[K] D) (B : D →ₗ[K] F) :
    finrank K (ker (M + B.comp A)) + finrank K ((ker M).map A) +
    finrank K ((ker M.dualMap).map B.dualMap) ≤
    finrank K (ker M) + finrank K D := by
  let T := M + B.comp A
  let S := (ker M.dualMap).map B.dualMap
  have inc : (ker T).map A ≤ S.dualCoannihilator := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hφ
    have e₁ : M x + B (A x) = 0 := LinearMap.mem_ker.mp hx
    have e₂ : y (M x) = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hy) x
    have e₃ := congrArg y e₁
    rw [map_add, e₂, zero_add, map_zero] at e₃
    exact e₃
  have eq : ker T ⊓ ker A = ker M ⊓ ker A := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker]
    by_cases h : A x = 0
    · simp [T,h]
    · simp [h]
  have hr₁ := restricted (ker T) A
  rw [eq] at hr₁
  have hr₂ := restricted (ker M) A
  have h₄ := Submodule.finrank_mono inc
  have h₅ := Subspace.finrank_add_finrank_dualCoannihilator_eq S
  change finrank K (ker T) + finrank K ((ker M).map A) + finrank K S ≤ _
  omega

omit [FiniteDimensional K E] [FiniteDimensional K D] [FiniteDimensional K F] in
/-- A later vector invisible to the observation used in this update already
belonged to the previous kernel. The statement also works in reverse. -/
theorem unchanged (M : E →ₗ[K] F) (P : E →ₗ[K] D) (T : D →ₗ[K] F)
    (x : E) (hx : P x = 0) : x ∈ ker (M + T.comp P) ↔ x ∈ ker M := by
  simp [hx]

/-- At time t, a new observation can recover a component missed many stages ago.
The component indexed by i records exactly the last earlier nonzero observation.
The loss at t is bounded by the sum of the remaining dimensions. -/
theorem delayed_bound (X : ℕ → Submodule K E) (P : ℕ → E →ₗ[K] D)
    (t : ℕ) (Z : ℕ → Submodule K D)
    (hinit : Function.Injective (P 0))
    (hprev : ∀ i < t, ∀ x ∈ X (i+1), P i x = 0 → x ∈ X i)
    (hmem : ∀ i < t, ∀ x ∈ X (i+1),
      (∀ j, i < j → j ≤ t → P j x = 0) → P i x ∈ Z i) :
    finrank K (X t ⊓ ker (P t) : Submodule K E) ≤
      ∑ i ∈ Finset.range t, finrank K (Z i) := by
  have go : ∀ s ≤ t, ∀ U : Submodule K E, U ≤ X s →
      (∀ j, s ≤ j → j ≤ t → ∀ x ∈ U, P j x = 0) →
      finrank K U ≤ ∑ i ∈ Finset.range s, finrank K (Z i) := by
    intro s
    induction s with
    | zero =>
      intro _ U _ hvan
      have ez : U = ⊥ := by
        apply le_bot_iff.mp
        intro x hx
        have h := hvan 0 le_rfl (Nat.zero_le _) x hx
        exact hinit (h.trans (map_zero _).symm)
      simp [ez]
    | succ s ih =>
      intro hs U hU hvan
      have inc : U.map (P s) ≤ Z s := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
        exact hmem s hs x (hU hx) (fun j hj hj' => hvan j hj hj' x hx)
      have lo : U ⊓ ker (P s) ≤ X s := by
        intro x hx
        exact hprev s hs x (hU hx.1) (LinearMap.mem_ker.mp hx.2)
      have van : ∀ j, s ≤ j → j ≤ t → ∀ x ∈ U ⊓ ker (P s), P j x = 0 := by
        intro j hj hj' x hx
        obtain ⟨hx₁,hx₂⟩ := Submodule.mem_inf.mp hx
        rcases hj.eq_or_lt with h|h
        · subst j
          exact LinearMap.mem_ker.mp hx₂
        · exact hvan j h hj' x hx₁
      have h₁ := ih (by omega) _ lo van
      have h₂ := Submodule.finrank_mono inc
      have h₃ := restricted U (P s)
      rw [Finset.sum_range_succ]
      omega
  apply go t le_rfl _ inf_le_left
  intro j hj hj' x hx
  have : j = t := by omega
  subst j
  exact LinearMap.mem_ker.mp hx.2


omit [FiniteDimensional K E] [FiniteDimensional K D] [FiniteDimensional K F] in
/-- If the left side is tested by a dual observation, its missed
subspace is unchanged as well. -/
theorem unchanged_dual (M : E →ₗ[K] F) (Q : D →ₗ[K] F) (T : E →ₗ[K] D)
    (y : Dual K F) (hy : Q.dualMap y = 0) :
    y ∈ ker (M + Q.comp T).dualMap ↔ y ∈ ker M.dualMap := by
  have eq : (M + Q.comp T).dualMap y = M.dualMap y := by
    ext x
    have e : y (Q (T x)) = 0 := DFunLike.congr_fun hy (T x)
    simp [LinearMap.dualMap_apply,e]
  rw [LinearMap.mem_ker, eq, LinearMap.mem_ker]

omit [FiniteDimensional K V] in
/-- The extra loss in one observation followed by a compression. -/
theorem nested (U : Submodule K E) (P : E →ₗ[K] D) (A : D →ₗ[K] V)
    (R : ℕ) (hp : 1024 * finrank K (U ⊓ ker P : Submodule K E) ≤ R)
    (ha : 64 * finrank K (U.map P ⊓ ker A : Submodule K D) ≤ R) :
    1024 * finrank K U ≤ 1024 * finrank K (U.map (A.comp P)) + 17 * R := by
  have h₁ := restricted U P
  have h₂ := restricted (U.map P) A
  rw [Submodule.map_comp]
  omega

omit [FiniteDimensional K F] in
/-- Sufficient inequalities for one round with a quota rounded upward.
If R is two, the new kernel is zero. -/
theorem contraction (M : E →ₗ[K] F) (A : E →ₗ[K] D) (B : D →ₗ[K] F)
    (R : ℕ)
    (hquota : 16 * finrank K D ≤ 16 * finrank K (ker M) + R)
    (h₁ : 1024 * finrank K (ker M) ≤ 1024 * finrank K ((ker M).map A) + 17 * R)
    (h₂ : 1024 * finrank K (ker M) ≤
      1024 * finrank K ((ker M.dualMap).map B.dualMap) + 17 * R) :
    1024 * finrank K (ker (M + B.comp A)) ≤ 98 * R := by
  have h := correction M A B
  omega

theorem two_quotas (R r₀ r₁ r₂ q₀ q₁ : ℕ) (hr : r₀ ≤ R) (hq₀ : 2*q₀ = R)
    (hq₁ : 4*q₁ = R)
    (h₁ : 1024 * r₁ + 2048 * min q₀ r₀ ≤ 1024 * (r₀ + q₀) + 34 * R)
    (h₂ : 1024 * r₂ + 2048 * min q₁ r₁ ≤ 1024 * (r₁ + q₁) + 34 * R) :
    1024 * r₂ ≤ 324 * R := by
  omega

end Linear
end
end RankDelay



/-!
Weighted survival recurrence for overlapping blocks of random bits.
-/
namespace RankDelay
noncomputable section
open Finset

/-- At step n+1 the mass removed by the test starting after step n-j
is at most w_j times the mass then surviving. No independence between
tests ending at the same time is required. -/
theorem one_sided (g w : ℕ → ℝ) (δ : ℝ)
    (hg : ∀ i, 0 ≤ g i) (hw : ∀ i, 0 ≤ w i) (hd : δ ≤ 1 / 2)
    (hs : ∀ n, (∑ j ∈ range (n+1), w j * 2^j) ≤ δ)
    (hc : ∀ n, g n - g (n+1) ≤ ∑ j ∈ range (n+1), w j * g (n-j)) :
    ∀ n, (1 - δ) * g n ≤ g (n+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have prev : ∀ j ≤ n, g (n-j) ≤ (2:ℝ)^j * g n := by
      intro j
      induction j with
      | zero => intro; simp
      | succ j inner =>
        intro hj
        have h₀ : n - (j+1) < n := by omega
        have h₁ := ih (n-(j+1)) h₀
        have h₂ : n-(j+1)+1 = n-j := by omega
        rw [h₂] at h₁
        have h₃ := inner (by omega)
        have h₄ := mul_le_mul_of_nonneg_right hd (hg (n-(j+1)))
        rw [pow_succ]
        linarith only [h₁, h₃, h₄]
    have low : (∑ j ∈ range (n+1), w j * g (n-j)) ≤ δ * g n := by
      calc
        _ ≤ ∑ j ∈ range (n+1), (w j * 2^j) * g n := by
          refine Finset.sum_le_sum ?_
          intro j hj
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (prev j (Nat.le_of_lt_succ (mem_range.mp hj))) (hw j)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hs n) (hg n)
    linarith only [low, hc n]

theorem survival (g : ℕ → ℝ) (δ : ℝ) (h₀ : g 0 = 1) (hd : δ ≤ 1 / 2)
    (hstep : ∀ n, (1 - δ) * g n ≤ g (n+1)) :
    ∀ n, (1 - δ)^n ≤ g n := by
  intro n
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    rw [pow_succ', mul_comm]
    exact (mul_le_mul_of_nonneg_right ih (by linarith)).trans
      ((mul_comm (g n) (1-δ)).le.trans (hstep n))

theorem geometric (n : ℕ) :
    ∑ j ∈ range n, (1 / 2:ℝ)^j ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    linarith

theorem dyadic_survival (g : ℕ → ℝ)
    (hg : ∀ i, 0 ≤ g i) (h₀ : g 0 = 1)
    (hc : ∀ n, g n - g (n+1) ≤
      ∑ j ∈ range (n+1), 2 * (1 / 256:ℝ)^(j+1) * g (n-j)) :
    ∀ n, (63 / 64:ℝ)^n ≤ g n := by
  have hw : ∀ n, (∑ j ∈ range (n+1), (2 * (1 / 256:ℝ)^(j+1)) * 2^j) ≤ 1/64 := by
    intro n
    calc
      _ ≤ ∑ j ∈ range (n+1), ((1 / 2:ℝ)^j) * (1/128) := by
        apply Finset.sum_le_sum
        intro j _
        have hpow : (1 / 128:ℝ)^j ≤ (1/2:ℝ)^j :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        rw [pow_succ]
        have e : (1/128:ℝ)^j = (1/256)^j * 2^j := by
          rw [← mul_pow]
          norm_num
        rw [e] at hpow
        linarith only [hpow]
      _ ≤ _ := by rw [← Finset.sum_mul]; linarith only [geometric (n+1)]
  have step := one_sided g (fun j => 2 * (1/256:ℝ)^(j+1)) (1/64)
    hg (fun _ => by positivity) (by norm_num) hw hc
  have all := survival g (1/64) h₀ (by norm_num) step
  rwa [show (1-1/64:ℝ) = 63/64 by norm_num] at all

end
end RankDelay



/-!
Deterministic rank trajectory with delayed recovery. All ranks are dimensions
over the test field. The hypotheses give local bounds, not a success or a
rank estimate at the end of the trajectory.
-/

namespace RankDelay
noncomputable section
open Module LinearMap Submodule Finset

theorem late_sum (f : ℕ → ℕ) (R c t : ℕ)
    (h : ∀ i < t, (2*c) * 2^(t-1-i) * f i ≤ R) :
    c * (∑ i ∈ Finset.range t, f i) ≤ R := by
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
    have prev : (2*c) * (∑ i ∈ Finset.range t, f i) ≤ R := by
      apply ih (2*c)
      intro i hi
      have hh := h i (by omega)
      rw [show t+1-1-i = (t-1-i)+1 by omega, pow_succ] at hh
      convert hh using 1
      ring
    have last := h t (by omega)
    simp only [Nat.succ_sub_one, Nat.sub_self, pow_zero, mul_one] at last
    rw [Finset.sum_range_succ, mul_add]
    rw [mul_assoc] at prev last
    omega

variable {K E F D : Type} [Field K]
  [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [FiniteDimensional K F]
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]

theorem tiny_hidden (X : ℕ → Submodule K E) (P : ℕ → E →ₗ[K] D)
    (t R : ℕ) (Z : ℕ → Submodule K D)
    (hinit : Function.Injective (P 0))
    (hprev : ∀ i < t, ∀ x ∈ X (i+1), P i x = 0 → x ∈ X i)
    (hmem : ∀ i < t, ∀ x ∈ X (i+1),
      (∀ j, i < j → j ≤ t → P j x = 0) → P i x ∈ Z i)
    (hsmall : ∀ i < t, 2048 * 2^(t-1-i) * finrank K (Z i) ≤ R) :
    1024 * finrank K (X t ⊓ ker (P t) : Submodule K E) ≤ R := by
  have hh := delayed_bound X P t Z hinit hprev hmem
  exact (Nat.mul_le_mul_left 1024 hh).trans (late_sum _ R 1024 t hsmall)

variable {L : ℕ → Type} [∀ i, AddCommGroup (L i)] [∀ i, Module K (L i)]
  [∀ i, FiniteDimensional K (L i)]

/-- On each side, an observation is used to update and to send later deliveries.
The subspaces Z t i control what is left invisible from each earlier i at time t.
A public rank budget is halved in each step. -/
theorem trajectory (h : ℕ) (R : ℕ → ℕ) (M : ℕ → E →ₗ[K] F)
    (P : ℕ → E →ₗ[K] D) (Q : ℕ → Dual K F →ₗ[K] D)
    (A : ∀ i, E →ₗ[K] L i) (B : ∀ i, L i →ₗ[K] F)
    (Z Z' : ℕ → ℕ → Submodule K D)
    (hsquare : finrank K E = finrank K F)
    (hstart : finrank K E ≤ R 0)
    (hpos : 0 < h) (hlast : R h = 1)
    (hr : ∀ i < h, 2 * R (i+1) = R i)
    (hp : Function.Injective (P 0)) (hq : Function.Injective (Q 0))
    (hM : ∀ i < h, M (i+1) = M i + (B i).comp (A i))
    (hP : ∀ i < h, ker (P i) ≤ ker (A i))
    (hQ : ∀ i < h, ker (Q i) ≤ ker (B i).dualMap)
    (hZ : ∀ t < h, ∀ i < t, ∀ x ∈ ker (M (i+1)),
        (∀ j, i < j → j ≤ t → P j x = 0) → P i x ∈ Z t i)
    (hZ' : ∀ t < h, ∀ i < t, ∀ x ∈ ker (M (i+1)).dualMap,
        (∀ j, i < j → j ≤ t → Q j x = 0) → Q i x ∈ Z' t i)
    (hsmall : ∀ t < h, ∀ i < t, 2048 * 2^(t-1-i) * finrank K (Z t i) ≤ R t)
    (hsmall' : ∀ t < h, ∀ i < t, 2048 * 2^(t-1-i) * finrank K (Z' t i) ≤ R t)
    (hwidth : ∀ t < h, 16 * finrank K (L t) ≤ 16 * finrank K (ker (M t)) + R t)
    (hA : ∀ t < h, finrank K (ker (M t)) ≤ R t →
        64 * finrank K ((ker (M t)).map (P t)) ≤
        64 * finrank K ((ker (M t)).map (A t)) + R t)
    (hB : ∀ t < h, finrank K (ker (M t)) ≤ R t →
        64 * finrank K ((ker (M t).dualMap).map (Q t)) ≤
        64 * finrank K ((ker (M t).dualMap).map (B t).dualMap) + R t) :
    Function.Injective (M h) := by
  have prevP : ∀ t < h, ∀ i < t, ∀ x ∈ ker (M (i+1)), P i x = 0 → x ∈ ker (M i) := by
    intro t ht i hi x hx hz
    have hw : A i x = 0 := LinearMap.mem_ker.mp (hP i (by omega) (LinearMap.mem_ker.mpr hz))
    rw [hM i (by omega), LinearMap.mem_ker] at hx
    simpa [LinearMap.mem_ker, hw] using hx
  have prevQ : ∀ t < h, ∀ i < t, ∀ y ∈ ker (M (i+1)).dualMap,
      Q i y = 0 → y ∈ ker (M i).dualMap := by
    intro t ht i hi y hy hz
    have hw : (B i).dualMap y = 0 :=
      LinearMap.mem_ker.mp (hQ i (by omega) (LinearMap.mem_ker.mpr hz))
    rw [hM i (by omega)] at hy
    exact (unchanged_dual (M i) (B i) (A i) y hw).mp hy
  have step : ∀ t < h, finrank K (ker (M t)) ≤ R t →
      1024 * finrank K (ker (M (t+1))) ≤ 98 * R t := by
    intro t ht ht'
    have h₁ := tiny_hidden (fun i => ker (M i)) P t (R t) (Z t)
      hp (prevP t ht) (hZ t ht) (hsmall t ht)
    have h₂ := tiny_hidden (fun i => ker (M i).dualMap) Q t (R t) (Z' t)
      hq (prevQ t ht) (hZ' t ht) (hsmall' t ht)
    dsimp only at h₁ h₂
    have r₁ := restricted (ker (M t)) (P t)
    have r₂ := restricted (ker (M t).dualMap) (Q t)
    have a₀ := hA t ht ht'
    have b₀ := hB t ht ht'
    have he := equal_kernel_dimensions (M t) hsquare
    rw [hM t ht]
    exact contraction (M t) (A t) (B t) (R t) (hwidth t ht) (by omega) (by omega)
  have inv : ∀ t ≤ h, finrank K (ker (M t)) ≤ R t := by
    intro t
    induction t with
    | zero =>
      intro _
      have h₀ := (M 0).finrank_range_add_finrank_ker
      omega
    | succ t ih =>
      intro ht
      have h₁ := step t ht (ih (by omega))
      have h₂ := hr t ht
      omega
  have h₁ := step (h-1) (by omega) (inv _ (by omega))
  have h₂ := hr (h-1) (by omega)
  rw [Nat.sub_add_cancel hpos] at h₁ h₂
  have hz : finrank K (ker (M h)) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

end
end RankDelay
