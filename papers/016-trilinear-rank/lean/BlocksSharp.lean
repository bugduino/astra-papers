import Admissible
import Blocks

/-! Sharp examples for ordinary and contraction slices in §§3–4. -/

namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
local notation "𝔹" => ZMod 2

/-- Attainment uses admissible slices only in the first direction. -/
theorem blocks_admissible (d k : ℕ) (hk : 0 < k) : Admissible (blocks d k) d 0 0 := by
  obtain ⟨v,φ,A,h⟩ := blocks_expansion d k hk
  refine ⟨⟨d,0,0,v,φ,A,0,0,0,0,0,0,?_⟩,rfl,rfl,rfl⟩
  intro u y
  simpa using h u y

/-- The lower bound applies even to unrestricted separated factors. -/
theorem blocks_slices_lower {d k m n l : ℕ} (h : Slices (blocks d k) m n l) :
    k*d ≤ k*m + n + l := by
  obtain ⟨L,Y,P,hP,hL,hY,hZ⟩ := h.subspaces
  exact (blocks_lower L Y P hP).trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left k hL) hY) hZ)

/-- At unit prices the ordinary slice rank attains the claimed uniform bound. -/
theorem blocks_uniform_sharp (d : ℕ) :
    IsLeast {x : ℕ | ∃ m n l, Slices (blocks d 1) m n l ∧ x = m+n+l} d ∧
    (d:ℝ) = arank (blocks d 1) / (Real.log (4/3) / Real.log 2) := by
  refine ⟨⟨⟨d,0,0,(blocks_admissible d 1 one_pos).slices,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨m,n,l,h,rfl⟩
    simpa using blocks_slices_lower h
  · have hp : 0 < Real.log (4/3) / Real.log 2 :=
      div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
    rw [eq_div_iff hp.ne', blocks_arank_one]

/-- Every positive price triple in the ratio k:1:1 attains the weighted bound on the blocks.
The displayed minimum is over contraction slices. -/
theorem blocks_weighted_sharp (d k : ℕ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) :
    IsLeast {x : ℝ | ∃ m n l, Admissible (blocks d k) m n l ∧
        x = (k*t)*m + t*n + t*l} ((k*t)*d) ∧
    (k*t)*d = (k*t) * arank (blocks d k) /
      (1 - Real.log (1 + (2:ℝ) ^ (-2 * (k*t) / (t+t))) / Real.log 2) := by
  refine ⟨⟨⟨d,0,0,blocks_admissible d k hk,by simp⟩,?_⟩,?_⟩
  · rintro _ ⟨m,n,l,h,rfl⟩
    have hh : (k:ℝ)*d ≤ k*m + n + (l:ℝ) := by exact_mod_cast blocks_slices_lower h.slices
    linarith only [mul_le_mul_of_nonneg_left hh ht.le]
  · have he : -2 * (k*t) / (t+t) = -(k:ℝ) := by field_simp; ring
    have hp : ((2:ℝ)^k)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) hk.ne')
    have hq : 0 < 1 - Real.log (1 + ((2:ℝ)^k)⁻¹) / Real.log 2 := by
      apply sub_pos.mpr
      exact (div_lt_one (Real.log_pos (by norm_num))).mpr
        (Real.log_lt_log (by positivity) (by linarith))
    rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast,
      eq_div_iff hq.ne', blocks_arank]
    ring

/-- Even on single binary blocks an ordinary slice upper bound uniform in
positive prices cannot improve the coefficient in the sum-of-prices bound. -/
theorem blocks_coefficient {C : ℝ}
    (h : ∀ k : ℕ, 0 < k → ∃ m n l, Slices (blocks 1 k) m n l ∧
      (k:ℝ)*m + n + l ≤ C * ((k:ℝ)+1+1) * arank (blocks 1 k)) : 1 ≤ C := by
  apply blocks_constant
  intro k hk
  obtain ⟨m,n,l,hs,hh⟩ := h k hk
  have hl : (k:ℝ)*1 ≤ k*m + n + (l:ℝ) := by exact_mod_cast blocks_slices_lower hs
  rw [mul_one] at hl
  rw [show (k:ℝ)+1+1 = k+2 by ring] at hh
  exact hl.trans hh

section Bit
local notation "V₁" => (Fin 1 × Fin 1 → 𝔹)
local notation "B₁" => (blocks 1 1)

/-- The zero matrix has two partners and the rank-one matrix has just one. -/
private theorem bit_counts {U V W : Type} [AddCommGroup U] [Module 𝔹 U]
    [AddCommGroup V] [Module 𝔹 V] [AddCommGroup W] [Module 𝔹 W]
    [FiniteDimensional 𝔹 V] [Fintype U] [Fintype V]
    (T : U →ₗ[𝔹] V →ₗ[𝔹] W) (e : U)
    (hu : Fintype.card U = 2) (hv : Fintype.card V = 2) (he : rk (T e) = 1) :
    vol (T 0) = 2 ∧ vol (T e) = 1 ∧ mass T = 3 ∧ tiltedRank T = 1/3 := by
  have hz : rk (T 0) = 0 := by rw [map_zero, rk, LinearMap.range_zero, finrank_bot]
  have hne : 0 ≠ e := by
    intro h
    rw [← h, hz] at he
    contradiction
  have hs : (univ : Finset U) = {0,e} := (eq_univ_of_card _ ((card_pair hne).trans hu.symm)).symm
  have h0 := cardinal (T 0)
  have h1 := cardinal (T e)
  rw [hz, pow_zero, mul_one, hv, Nat.cast_ofNat] at h0
  norm_num [he, hv, ZMod.card] at h1
  have hm : mass T = 3 := by rw [mass, hs, sum_pair hne, h0, h1]; norm_num
  refine ⟨h0,h1,hm,?_⟩
  rw [tiltedRank, hm, hs, sum_pair hne, hz, he, h0, h1]
  norm_num

private theorem bit_flip_counts :
    vol ((B₁).flip 0) = 2 ∧ vol ((B₁).flip 1) = 1 ∧ mass (B₁).flip = 3 ∧
      tiltedRank (B₁).flip = 1/3 := by
  apply bit_counts _ _ (by simp [Fintype.card_fun, ZMod.card])
    (by simp [Fintype.card_fun, ZMod.card])
  have hi : Function.Injective ((B₁).flip 1) := by
    intro x y he
    funext i
    simpa using congrFun he (i,0)
  rw [rk, LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]

theorem blocks_bit_tilted : tiltedRank B₁ = 1/3 ∧ tiltedRank (B₁).flip = 1/3 := by
  refine ⟨?_, bit_flip_counts.2.2.2⟩
  have hr : rk (B₁ 1) = 1 := by
    have hi : Function.Injective (B₁ 1) := by
      intro x y he
      funext i
      simpa using congrFun he i
    rw [rk, LinearMap.finrank_range_of_inj hi, finrank_pi]
    simp
  exact (bit_counts B₁ 1 (by simp [Fintype.card_fun, ZMod.card])
    (by simp [Fintype.card_fun, ZMod.card]) hr).2.2.2

private theorem bit_second : Admissible B₁ 0 1 0 := by
  refine ⟨⟨0,1,0,0,0,0,fun _ => 1,fun _ => LinearMap.proj (0,0),
    fun _ => (B₁).flip 1,0,0,0,?_⟩,rfl,rfl,rfl⟩
  intro u y
  funext i
  rw [Subsingleton.elim i (0,0)]
  simp [mul_comm]

private theorem bit_third : Admissible B₁ 0 0 1 := by
  refine ⟨⟨0,0,1,0,0,0,0,0,0,fun _ => (B₁).compr₂ (LinearMap.proj (0,0)),
    fun _ => 1,fun _ => 1,?_⟩,rfl,rfl,rfl⟩
  intro u y
  funext i
  rw [Subsingleton.elim i (0,0)]
  simp

/-- Sample the second coordinate of a uniform vanishing pair. At zero, use
a fair coin to pick the second or third direction. Otherwise pick the first. -/
theorem blocks_bit_law :
    ∃ D : Law (ContractionSlices B₁), D.mean (fun z => z.m) = 1/3 ∧
      D.mean (fun z => z.n) = 1/3 ∧ D.mean (fun z => z.k) = 1/3 := by
  obtain ⟨a,ha,ha',ha''⟩ := blocks_admissible 1 1 one_pos
  obtain ⟨b,hb,hb',hb''⟩ := bit_second
  obtain ⟨c,hc,hc',hc''⟩ := bit_third
  let w := fun v : V₁ => vol ((B₁).flip v) / mass (B₁).flip
  have hp (v) : 0 ≤ w v := (div_pos (vol_pos _) (mass_pos _)).le
  have hn : ∑ v, w v = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self (mass_pos _).ne'
  let d := fun v : V₁ => if v = 0 then (Law.point b).coin (Law.point c) else Law.point a
  refine ⟨Law.mix w hp hn d (fun _ z => z),?_⟩
  have hs : (univ : Finset V₁) = {0,1} := by
    apply Eq.symm
    apply eq_univ_of_card
    rw [card_pair zero_ne_one]
    simp [Fintype.card_fun, ZMod.card]
  obtain ⟨h0,h1,hm,_⟩ := bit_flip_counts
  rw [map_zero] at h0
  have h (f : ContractionSlices B₁ → ℝ) :
      (Law.mix w hp hn d (fun _ z => z)).mean f = 2/3*((f b + f c)/2) + 1/3*f a := by
    rw [Law.mean_mix, hs, sum_pair zero_ne_one]
    simp [d, w, Law.mean_coin, h0,h1,hm]
  simp only [h,ha,ha',ha'',hb,hb',hb'',hc,hc',hc'']
  norm_num

/-- A deterministic decomposition cannot meet all three analytic rank caps. -/
theorem blocks_bit_no_deterministic {m n l : ℕ} (h : Slices B₁ m n l) :
    ¬ ((m:ℝ) ≤ arank B₁ ∧ (n:ℝ) ≤ arank B₁ ∧ (l:ℝ) ≤ arank B₁) := by
  have hr : arank B₁ < 1 := by
    rw [blocks_arank_one, Nat.cast_one, one_mul]
    exact (div_lt_one (Real.log_pos (by norm_num))).mpr
      (Real.log_lt_log (by norm_num) (by norm_num))
  rintro ⟨hm,hn,hl⟩
  have hm' := Nat.cast_lt_one.mp (hm.trans_lt hr)
  have hn' := Nat.cast_lt_one.mp (hn.trans_lt hr)
  have hl' := Nat.cast_lt_one.mp (hl.trans_lt hr)
  have := blocks_slices_lower h
  omega

end Bit
end
end ThreeSlices
