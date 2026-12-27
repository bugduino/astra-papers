import Agreement.Factors
import Agreement.Density
import Agreement.Counting

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F I : Type} [Field F] [Fintype F] [Fintype I] {n j r : ℕ}

theorem finite_tail (n : ℕ) : (∑ i ∈ range n, (1/2:ℝ)^(i+1)) < 1 := by
  have he (m : ℕ) : (∑ i ∈ range m, (1/2:ℝ)^(i+1)) + (1/2:ℝ)^m = 1 := by
    induction m with
    | zero => norm_num
    | succ k h =>
      rw [sum_range_succ,pow_succ]
      linarith
  linarith [he n, show 0 < (1/2:ℝ)^n by positivity]

theorem avoid [Nonempty I] (bad : Mat F n → Finset I)
    (cnt : ∀ Z : Mat F n, Z ≠ 0 →
      (Q F)^(2*Z.rank*n) * (bad Z).card ≤ (Fintype.card I:ℝ)*(1/2:ℝ)^Z.rank) :
    ∃ x : I, ∀ Z : Mat F n, x ∈ bad Z → Z = 0 := by
  let R (k : ℕ) := univ.filter (fun Z : Mat F n => Z.rank = k+1)
  let B (k : ℕ) := (R k).biUnion bad
  have h (k : ℕ) :
      ((B k).card : ℝ) ≤ (Fintype.card I:ℝ)*(1/2:ℝ)^(k+1) := by
    let L := Q F ^ (2*(k+1)*n)
    let T := (Fintype.card I:ℝ)*(1/2:ℝ)^(k+1)
    have hq : 0 < Q F := lt_trans zero_lt_one (field_gt F)
    have hl : 0 < L := by unfold L; positivity
    have hr : ((R k).card:ℝ) ≤ L := by
      unfold L Q R
      exact_mod_cast rank_count F n (k+1)
    have ht : 0 ≤ T := by unfold T; positivity
    have hu : (B k).card ≤ ∑ Z ∈ R k, (bad Z).card := card_biUnion_le
    refine le_trans (Nat.cast_le.mpr hu) ?_
    rw [Nat.cast_sum]
    apply le_of_mul_le_mul_left _ hl
    rw [mul_sum]
    calc
      _ ≤ ∑ _Z ∈ R k, T := by
        apply sum_le_sum
        intro Z hZ
        have e : Z.rank = k+1 := (mem_filter.mp hZ).2
        have z : Z ≠ 0 := by intro hz; rw [hz, Matrix.rank_zero] at e; omega
        have c := cnt Z z
        rw [e] at c
        exact c
      _ ≤ L*T := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hr ht
  have hs : (((range n).biUnion B).card:ℝ) < Fintype.card I := by
    have hu : ((range n).biUnion B).card ≤ ∑ k ∈ range n, (B k).card := card_biUnion_le
    refine lt_of_le_of_lt (Nat.cast_le.mpr hu) ?_
    rw [Nat.cast_sum]
    refine lt_of_le_of_lt (sum_le_sum (fun k _ => h k)) ?_
    rw [← mul_sum]
    exact mul_lt_of_lt_one_right (by positivity) (finite_tail n)
  have ex : ∃ x : I, x ∉ (range n).biUnion B := by
    by_contra! h'
    have hc : (range n).biUnion B = univ := eq_univ_of_forall h'
    rw [hc,card_univ] at hs
    exact lt_irrefl _ hs
  obtain ⟨x,hx⟩ := ex
  refine ⟨x,?_⟩
  intro Z hZ
  by_contra z
  have hp := rank_positive z
  have hh : Z.rank ≤ n := Matrix.rank_le_width Z
  exact hx (mem_biUnion.mpr ⟨Z.rank-1,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨Z,mem_filter.mpr ⟨mem_univ _,by omega⟩,hZ⟩⟩)

theorem power_estimate {q α h : ℝ} (hq : 2 ≤ q) (hn : 0 < (n:ℝ)) (hr : 0 < r)
    (hh : h ≤ (1-α)*n*n) (hj : 3 ≤ ((j:ℝ)*α-2)*n-7*j) :
    q^(2*r*n) * (64*((r:ℝ)+1) * q ^ ((r:ℝ)*h/n-r*n)) ^ j ≤ (1/2:ℝ)^r := by
  have pq : 0 < q := by linarith
  have pre : 64*((r:ℝ)+1) ≤ q^(7*r) := by
    have h1 : (r:ℝ)+1 ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n:=r))
    calc
      _ ≤ (2:ℝ)^(6*r)*2^r := mul_le_mul (by
        have h6 := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 6 ≤ 6*r by omega)
        norm_num at h6
        exact h6) h1 (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_add,show 6*r+r=7*r by omega]; gcongr
  have ex : (2:ℝ)*r*n+(7*r+((r:ℝ)*h/n-r*n))*j ≤ -(r:ℝ) := by
    have h1 : (r:ℝ)*h/n ≤ r*((1-α)*n) := by
      apply (div_le_iff₀ hn).mpr
      convert mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg r : (0:ℝ) ≤ r) using 1
      ring
    nlinarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg j : (0:ℝ) ≤ j),
      mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg r : (0:ℝ) ≤ r),Nat.cast_nonneg (α:=ℝ) r]
  calc
    _ ≤ q^(2*r*n) * (q^(7*r) * q ^ ((r:ℝ)*h/n-r*n)) ^ j := by gcongr
    _ ≤ q^(-(r:ℝ)) := by
      rw [← Real.rpow_natCast q (2*r*n),← Real.rpow_natCast q (7*r),← Real.rpow_add pq,
        ← Real.rpow_mul_natCast pq.le,← Real.rpow_add pq]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      exact ex
    _ ≤ _ := by
      rw [Real.rpow_neg pq.le,Real.rpow_natCast,one_div,inv_pow]
      exact inv_anti₀ (by positivity : 0 < (2:ℝ)^r) (by gcongr)
end
end Agreement
