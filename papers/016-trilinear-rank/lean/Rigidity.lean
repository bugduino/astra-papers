import Induction
import HolderApply

/-! No slack is allowed at any pivot in the equality case. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
variable {T : U →ₗ[F] V →ₗ[F] W} {X : Submodule F V} {Z : Submodule F W}
variable [Fintype F] [Fintype U] [FiniteDimensional F U] [FiniteDimensional F V]
  [FiniteDimensional F W] {B C s x : ℝ}

theorem moment_rule (T : U →ₗ[F] V →ₗ[F] W) (hb : 0 < B) (hc : 0 < C) :
    MomentRule T B C := fun _ _ _ f => moment hb hc f

theorem pivot_tight (hb : 0 < B) (hc : 0 < C) (f : Floor T X Z (bits F) B C s)
    (hx : 0 < x) (hx1 : x < 1)
    (he : gen T X Z ((B+C)/2) x = hh x ^ s) (a : U) :
    joint T X Z ((B+C)/2) x a = hh (x^2)^s * weight T X Z ((B+C)/2) (x/hh (x^2)) a ∧
    joint T X Z ((B+C)/2) x a = av (proj T X Z ((B+C)/2) x a) := by
  let K := (B+C)/2
  have hz : x^2 ≤ 1 := by nlinarith
  obtain ⟨ht,hy,hy1,hid⟩ := transform x hx.le
  let t := hh (x^2)
  let y := x/t
  change 0 < t at ht
  change 0 ≤ y at hy
  change y ≤ 1 at hy1
  change t * hh y = hh x ^ 2 at hid
  let cap := fun u => t^s * weight T X Z K y u
  have low (u : U) : joint T X Z K x u ≤ av (proj T X Z K x u) :=
    av_le (weight_le hx hx1.le (by unfold K; positivity) u)
  have high (u : U) : av (proj T X Z K x u) ≤ cap u :=
    proj_two hx (show 2*K=B+C by unfold K; ring) u (moment hb hc (f.left u) _ (sq_nonneg _) hz)
      (moment hb hc (f.right u) _ (sq_nonneg _) hz)
  have eq : joint T X Z K x a = cap a := by
    refine le_antisymm ((low a).trans (high a)) (le_of_not_gt (fun h => ?_))
    have hhj := av_lt (fun u => (low u).trans (high u)) h
    change av (fun u => av (fun v => weight T X Z K x v * weight T X Z K x (v+u))) <
        av (fun u => t^s * weight T X Z K y u) at hhj
    rw [av_product,av_mul] at hhj
    change gen T X Z ((B+C)/2) x ^2 < t^s * gen T X Z ((B+C)/2) y at hhj
    rw [he] at hhj
    have hh2 := hhj.trans_le (mul_le_mul_of_nonneg_left (moment hb hc f y hy hy1)
      (Real.rpow_pos_of_pos ht _).le)
    rw [← Real.mul_rpow ht.le (hh_pos hy).le,hid,← Real.rpow_natCast_mul (hh_pos hx.le).le,
        ← Real.rpow_mul_natCast (hh_pos hx.le).le,mul_comm] at hh2
    exact (lt_irrefl _ hh2)
  exact ⟨eq,(low a).antisymm ((high a).trans_eq eq.symm)⟩

theorem eq_at_sq (hb : 0 < B) (hc : 0 < C) (f : Floor T X Z (bits F) B C s)
    (hx : 0 < x) (hx1 : x < 1) (he : gen T X Z ((B+C)/2) x = hh x ^ s) :
    gen T X Z ((B+C)/2) (x^2) = hh (x^2)^s := by
  have h := (pivot_tight hb hc f hx hx1 he 0).1
  have hz : hit (T 0) X Z = 0 := (hit_zero_iff _).mpr (Submodule.zero_mem _)
  have e (i : U) : weight T X Z ((B+C)/2) x i * weight T X Z ((B+C)/2) x (i+0) =
      weight T X Z ((B+C)/2) (x^2) i := by
    rw [add_zero,← pow_two]
    simpa only [Real.rpow_two] using weight_pow (T:=T) (X:=X) (Z:=Z) hx.le 2 ((B+C)/2) i
  have h0 : weight T X Z ((B+C)/2) (x/hh (x^2)) 0 = 1 := by rw [weight,hz,Nat.cast_zero,mul_zero,Real.rpow_zero]
  unfold joint at h
  simp_rw [e,h0,mul_one] at h
  exact h

theorem eq_iterate (hb : 0 < B) (hc : 0 < C) (f : Floor T X Z (bits F) B C s)
    (hx : 0 < x) (hx1 : x < 1) (he : gen T X Z ((B+C)/2) x = hh x ^ s) (n : ℕ) :
    gen T X Z ((B+C)/2) (x^(2^n:ℕ)) = hh (x^(2^n:ℕ))^s := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ 2, pow_mul]
    exact eq_at_sq hb hc f (by positivity) (pow_lt_one₀ hx.le hx1 (by positivity)) ih

omit [FiniteDimensional F V] [FiniteDimensional F U] [FiniteDimensional F W] [Fintype F] [Fintype U] in
theorem hit_vanish (L : V →ₗ[F] W) (h : X.map L ≤ Z) : hit L X Z = 0 := by
  rw [hit, inf_eq_left.mpr (Submodule.map_le_iff_le_comap.mp h),Nat.sub_self]

omit [FiniteDimensional F U] [FiniteDimensional F W] [Fintype F] [Fintype U] in
theorem strict_pair {a : U} (ha : T a ≠ 0) {r : F} (hr : r ≠ 0) (hr' : r + 1 ≠ 0)
    (hx : 0 < x) (hx1 : x < 1) {K : ℝ} (hk : 0 < K) :
    weight T ⊤ ⊥ K x (r • a) * weight T ⊤ ⊥ K x (r • a + a) <
    proj T ⊤ ⊥ K x a (r • a) := by
  have hrk : 0 < rk (T a) :=
    Nat.pos_of_ne_zero (fun e => ha (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp e)))
  have left : hit ((r+1) • T a) (⊤ ⊓ (⊥ : Submodule F W).comap (T a)) ⊥ = 0 := by
    apply hit_vanish
    rintro _ ⟨v,hv,rfl⟩
    exact (⊥ : Submodule F W).smul_mem (r+1) hv.2
  have right : hit (r • T a) ⊤ (⊥ ⊔ Submodule.map (T a) ⊤) = 0 := by
    apply hit_vanish
    rintro _ ⟨v,hv,rfl⟩
    exact Submodule.mem_sup_right ((Submodule.map (T a) ⊤).smul_mem r
      (Submodule.mem_map_of_mem hv))
  have hs : r • a + a = (r+1) • a := by rw [add_smul,one_smul]
  unfold proj weight
  rw [hs,map_smul,map_smul,left,right,Nat.cast_zero,mul_zero,Real.rpow_zero,one_mul,mul_one,
    hit_full,hit_full,hit_full,rk,rk,rk,LinearMap.range_smul _ r hr,LinearMap.range_smul _ _ hr',
    ← Real.rpow_add hx]
  exact Real.rpow_lt_rpow_of_exponent_gt hx hx1
    (lt_add_of_pos_right _ (mul_pos hk (Nat.cast_pos.mpr hrk)))

theorem moment_strict (hb : 0 < B) (hc : 0 < C) (f : Floor T ⊤ ⊥ (bits F) B C s)
    (hx : 0 < x) (hx1 : x < 1) (hq : 2 < Fintype.card F) (ht : T ≠ 0) :
    gen T ⊤ ⊥ ((B+C)/2) x < hh x ^ s := by
  obtain ⟨a,ha⟩ : ∃ a, T a ≠ 0 := by
    by_contra! h
    exact ht (LinearMap.ext h)
  obtain ⟨r,hr,hr'⟩ : ∃ r : F, r ≠ 0 ∧ r+1 ≠ 0 := by
    by_contra! h
    have H : (univ : Finset F) ⊆ {0,-1} := by
      intro i _
      by_cases hi : i = 0
      · simp [hi]
      · simp [eq_neg_of_add_eq_zero_left (h i hi)]
    have hc' := card_le_card H
    rw [card_univ] at hc'
    have h' := card_insert_le (0:F) {-1}
    rw [card_singleton] at h'
    omega
  refine (moment hb hc f x hx.le hx1.le).lt_of_ne (fun he => ?_)
  have h := (pivot_tight hb hc f hx hx1 he a).2
  exact (av_lt (weight_le hx hx1.le (show 0 ≤ (B+C)/2 by positivity) a)
    (strict_pair ha hr hr' hx hx1 (by positivity))).ne h
end
end ThreeSlices
