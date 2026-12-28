import Averages
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Recovering the rank spectrum from the repeated-squaring sequence

On positive inputs tending to zero, finite sums of distinct real powers
determine their coefficients. This avoids any appeal to analytic continuation.
-/

namespace ThreeSlices
noncomputable section
open Finset Filter Topology
open scoped Classical

variable {y : ℕ → ℝ}

/-- Divide by the smallest exponent with nonzero coefficient. Every other
term in the support tends to zero, leaving that coefficient alone. -/
private theorem powers_unique (M : Finset ℝ) (c : ℝ → ℝ) (hy : ∀ n, 0 < y n)
    (hlim : Tendsto y atTop (𝓝 0)) (he : ∀ n, ∑ t ∈ M, c t * y n ^ t = 0) :
    ∀ t ∈ M, c t = 0 := by
  intro u hu
  by_contra hne
  let S := M.filter fun t => c t ≠ 0
  obtain ⟨z,hz,hmin⟩ := S.exists_min_image id ⟨u,mem_filter.mpr ⟨hu,hne⟩⟩
  have hsum (n : ℕ) : ∑ t ∈ S, c t * y n ^ (t - z) = 0 := by
    simp_rw [Real.rpow_sub (hy n), ← mul_div_assoc, ← sum_div]
    have h : ∑ t ∈ S, c t * y n ^ t = ∑ t ∈ M, c t * y n ^ t := by
      apply sum_subset (filter_subset _ _)
      intro t ht hs
      have hct : c t = 0 := by
        by_contra h'
        exact hs (mem_filter.mpr ⟨ht,h'⟩)
      rw [hct,zero_mul]
    rw [h,he,zero_div]
  have hl : Tendsto (fun n => ∑ t ∈ S, c t * y n ^ (t - z)) atTop
      (𝓝 (∑ t ∈ S, c t * (0:ℝ) ^ (t - z))) := by
    apply tendsto_finset_sum
    intro t ht
    exact (hlim.rpow_const (Or.inr (sub_nonneg.mpr (hmin t ht)))).const_mul _
  have hzero : (∑ t ∈ S, c t * (0:ℝ) ^ (t - z)) = 0 :=
    tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hsum n).symm))
  rw [sum_eq_single_of_mem z hz,sub_self,Real.rpow_zero,mul_one] at hzero
  · exact (mem_filter.mp hz).2 hzero
  · intro t _ ht
    rw [Real.zero_rpow (sub_ne_zero.mpr ht),mul_zero]

/-- Collect terms with equal exponent, keeping a common index set M for both sides. -/
private def powerCoeff {α : Type} (S : Finset α) (e c : α → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, if e i = t then c i else 0

private theorem group_powers {α : Type} (S : Finset α) (e c : α → ℝ) (M : Finset ℝ)
    (hM : ∀ i ∈ S, e i ∈ M) (z : ℝ) :
    ∑ t ∈ M, powerCoeff S e c t * z ^ t = ∑ i ∈ S, c i * z ^ e i := by
  simp only [powerCoeff,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem (e i) (hM i hi),if_pos rfl]
  intro t _ ht
  rw [if_neg ht.symm,zero_mul]

variable {I : Type} [Fintype I] [Nonempty I] {b s x : ℝ} {d : ℕ}

omit [Nonempty I] in
/-- The limit of the averages identifies the exponent on the right. -/
private theorem spectrum_dimension (r : I → ℕ) (hb : 0 < b)
    (h0 : av (fun i => if r i = 0 then (1:ℝ) else 0) = (1/2:ℝ)^(d:ℝ))
    (hlim : Tendsto y atTop (𝓝 0))
    (he : ∀ n, av (fun i => (y n)^(b * (r i:ℝ))) = hh (y n)^s) : s = (d:ℝ) := by
  have hl : Tendsto (fun n => av (fun i => (y n)^(b * (r i:ℝ)))) atTop
      (𝓝 (av (fun i => if r i = 0 then (1:ℝ) else 0))) := by
    unfold av
    apply Tendsto.div_const
    apply tendsto_finset_sum
    intro i _
    have hi := hlim.rpow_const (p := b * (r i:ℝ)) (Or.inr (by positivity))
    by_cases h : r i = 0
    · simp [h]
    · rwa [if_neg h, ← Real.zero_rpow (mul_ne_zero hb.ne' (Nat.cast_ne_zero.mpr h))]
  have hhlim : Tendsto (fun n => hh (y n)) atTop (𝓝 (1/2:ℝ)) := by
    simpa only [hh,add_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).add hlim).div_const 2
  have hr := hhlim.rpow_const (p := s) (Or.inl (by norm_num))
  rw [h0] at hl
  apply (Real.rpow_right_inj (by norm_num : (0:ℝ)<1/2) (by norm_num)).mp
  exact tendsto_nhds_unique hr (hl.congr' (Eventually.of_forall he))

private theorem zero_count (r : I → ℕ)
    (h0 : av (fun i => if r i = 0 then (1:ℝ) else 0) = (1/2:ℝ)^(d:ℝ)) :
    ((univ.filter fun i => r i = 0).card : ℝ) = (1/2:ℝ)^d * Fintype.card I := by
  rw [av, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Real.rpow_natCast,
    div_eq_iff (by positivity)] at h0
  exact h0

/-- After identifying s with d, the right side is a polynomial. At every
real exponent its coefficient counts indices of that scaled rank. -/
private theorem spectrum_coeff (r : I → ℕ)
    (h0 : av (fun i => if r i = 0 then (1:ℝ) else 0) = (1/2:ℝ)^(d:ℝ))
    (hy : ∀ n, 0 < y n) (hlim : Tendsto y atTop (𝓝 0))
    (he : ∀ n, av (fun i => (y n)^(b * (r i:ℝ))) = hh (y n)^(d:ℝ)) (z : ℝ) :
    ((univ.filter fun i => b * (r i:ℝ) = z).card : ℝ) =
    ((univ.filter fun i => r i = 0).card : ℝ) *
      ∑ m ∈ range (d+1), if (m:ℝ) = z then (d.choose m : ℝ) else 0 := by
  let e : I → ℝ := fun i => b * r i
  let N := ((univ.filter fun i => r i = 0).card : ℝ)
  let A := powerCoeff univ e (fun _ => 1)
  let D := powerCoeff (range (d+1)) (fun m => (m:ℝ)) (fun m => (d.choose m:ℝ))
  let M := insert z ((univ.image e) ∪ ((range (d+1)).image fun m : ℕ => (m:ℝ)))
  have ha (i : I) (hi : i ∈ univ) : e i ∈ M :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem e hi))
  have hd (m : ℕ) (hm : m ∈ range (d+1)) : (m:ℝ) ∈ M :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (fun m : ℕ => (m:ℝ)) hm))
  have hsum (n : ℕ) : ∑ t ∈ M, (A t - N * D t) * (y n)^t = 0 := by
    have hn := he n
    rw [av, div_eq_iff (by positivity), hh, Real.rpow_natCast,
      show (1+y n)/2 = (1/2:ℝ) * (y n+1) by ring, mul_pow] at hn
    simp_rw [sub_mul, mul_assoc N]
    rw [sum_sub_distrib, ← mul_sum, sub_eq_zero]
    unfold A D
    rw [group_powers _ _ _ M ha, group_powers _ _ _ M hd]
    simp only [one_mul,e,Real.rpow_natCast]
    rw [hn, show N = _ from zero_count r h0]
    have hbin : ∑ m ∈ range (d+1), (d.choose m:ℝ) * (y n)^m = (y n + 1)^d := by
      rw [add_pow]
      exact sum_congr rfl fun m _ => by rw [one_pow,mul_one,mul_comm]
    rw [hbin]
    ring
  have hc := powers_unique M (fun t => A t - N * D t) hy hlim hsum z (mem_insert_self _ _)
  have heq : A z = ((univ.filter fun i => b * (r i:ℝ) = z).card : ℝ) := by
    unfold A powerCoeff e
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← heq]
  exact sub_eq_zero.mp hc

/-- The zero mass determines s. Equality on the repeated-squaring sequence
then forces integral scaled ranks, a prescribed multiplicity at one, and
an index attaining d. No assumption of injectivity of the indexing is needed. -/
theorem spectrum (r : I → ℕ) {b s x : ℝ} {d : ℕ} (hb : 0 < b)
    (h0 : av (fun i => if r i = 0 then (1:ℝ) else 0) = (1/2:ℝ)^(d:ℝ))
    (hx : 0 < x) (hx1 : x < 1)
    (he : ∀ n : ℕ, av (fun i => (x^(2^n : ℕ))^(b * (r i:ℝ))) = hh (x^(2^n : ℕ))^s) :
    s = (d:ℝ) ∧ (∀ i, ∃ t : ℕ, b * (r i:ℝ) = (t:ℝ)) ∧
    (0 < d → ∃ k : ℕ, 0 < k ∧ b * (k:ℝ) = 1 ∧
      ((univ.filter fun i => r i = k).card:ℝ) =
        (d:ℝ) * ((univ.filter fun i => r i = 0).card:ℝ)) ∧
    ∃ i, b * (r i:ℝ) = (d:ℝ) := by
  let y := fun n : ℕ => x^(2^n : ℕ)
  have hy (n : ℕ) : 0 < y n := pow_pos hx _
  have hlim : Tendsto y atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hx1).comp
      (Nat.tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ)))
  have hs := spectrum_dimension r hb h0 hlim he
  refine ⟨hs,?_⟩
  subst s
  have hc := spectrum_coeff r h0 hy hlim he
  let N := ((univ.filter fun i => r i = 0).card : ℝ)
  have hN : 0 < N := by
    unfold N
    rw [zero_count r h0]
    positivity
  have hcount (m : ℕ) (hm : m ≤ d) :
      ((univ.filter fun i => b * (r i:ℝ) = (m:ℝ)).card : ℝ) = N * (d.choose m : ℝ) := by
    rw [hc, sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_of_le hm)), if_pos rfl]
    intro t _ ht
    exact if_neg (by exact_mod_cast ht)
  have hex (m : ℕ) (hm : m ≤ d) : ∃ i, b * (r i:ℝ) = (m:ℝ) := by
    have hpos : 0 < ((univ.filter fun i => b * (r i:ℝ) = (m:ℝ)).card : ℝ) := by
      rw [hcount m hm]
      exact mul_pos hN (Nat.cast_pos.mpr (Nat.choose_pos hm))
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨i,(mem_filter.mp hi).2⟩
  refine ⟨?_,?_,hex d le_rfl⟩
  · intro i
    by_contra! h
    let z := b * (r i:ℝ)
    have hpos : 0 < ((univ.filter fun j => b * (r j:ℝ) = z).card : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    have hzero : (∑ m ∈ range (d+1), if (m:ℝ) = z then (d.choose m:ℝ) else 0) = 0 :=
      sum_eq_zero fun m _ => if_neg (h m).symm
    rw [hc,hzero,mul_zero] at hpos
    exact lt_irrefl _ hpos
  · intro hd
    obtain ⟨i,hi⟩ := hex 1 hd
    rw [Nat.cast_one] at hi
    have hk : 0 < r i := Nat.pos_of_ne_zero fun hz => by simp [hz] at hi
    refine ⟨r i,hk,hi,?_⟩
    have hf : (univ.filter fun j => b * (r j:ℝ) = ((1:ℕ):ℝ)) =
        (univ.filter fun j => r j = r i) := by
      ext j
      simp only [mem_filter,mem_univ,true_and,Nat.cast_one]
      rw [← hi,mul_right_inj' hb.ne',Nat.cast_inj]
    have h := hcount 1 hd
    rw [hf,Nat.choose_one_right,mul_comm N] at h
    exact h

end
end ThreeSlices
