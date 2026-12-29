import Scales021
import Sparse021
import Binary021

/-!
Numerical specialization of the counting and scale bounds.
Natural powers of two avoid an asymptotic threshold or rounding convention.
-/

namespace Params021
open scoped Classical

variable {k q n b m c d l : ℕ}

/-- The chosen dyadic parameter is a multiple of 128. -/
theorem quota (hk : 128 ≤ k) (hq : q = 2 ^ k) : 128 * (q / 128) = q := by
  apply Nat.mul_div_cancel'
  rw [hq]
  exact Nat.pow_dvd_pow 2 (show 7 ≤ k by omega)

/-- A bound for the logarithmic size of the set of tests. -/
private lemma tests_small (hk : 128 ≤ k) (hq : q = 2 ^ k) :
    1 + q ^ 2 * (1024 * k * q) ≤ 2 ^ (5 * k) := by
  have hkq : k < q := by rw [hq]; exact Nat.lt_pow_self (by decide)
  have hbig : 1024 ≤ q := by
    rw [hq]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 10 ≤ k by omega)
  have hp : 0 < q := by omega
  have hlt : q ^ 2 * (1024 * k * q) < q ^ 5 := by
    calc
      _ = 1024 * k * q ^ 3 := by ring
      _ < 1024 * q * q ^ 3 :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hkq (by decide)) (Nat.pow_pos hp)
      _ ≤ q * q * q ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbig)
      _ = q ^ 5 := by ring
  rw [Nat.mul_comm 5 k, pow_mul, ← hq]
  omega

/-- All the size inequalities needed by Scales021. -/
theorem size (hk : 128 ≤ k) (hq : q = 2 ^ k) (hn : n = q ^ 2)
    (hb : b = 1024 * k * q) (hm : m = n * b)
    (hd : d = q / 128) (hl : l = 2 ^ (8 * k * q)) (hc : c ≤ (1 + m) ^ q) :
    Scales021.Size n b m c d l := by
  have hkq : k < q := by rw [hq]; exact Nat.lt_pow_self (by decide)
  have hp : 0 < q := by omega
  have hq1 : 1 ≤ q := hp
  have hdq : 128 * d = q := by rw [hd]; exact quota hk hq
  have hld : 2 ≤ l := by
    rw [hl]
    exact Nat.one_lt_pow (by positivity) (by decide)
  have htest : 1 + m ≤ 2 ^ (5 * k) := by
    rw [hm, hn, hb]
    exact tests_small hk hq
  have hterm : (1 + m) ^ q ≤ l ^ 2 := by
    apply (Nat.pow_le_pow_left htest q).trans
    rw [hl, ← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_assoc 5, Nat.mul_assoc 8]
    omega
  refine ⟨hld, by omega, ?_, ?_, ?_, ?_, hc.trans hterm, ?_⟩
  · rw [hdq, hn, pow_two]
    exact Nat.le_mul_of_pos_right q hp
  · rw [hl, ← pow_mul, hb]
    congr 1
    ring
  · rw [hn, hl, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have haux : 128 * d ≤ (16 * k) * d :=
      Nat.mul_le_mul_right _ (by omega)
    calc
      q ^ 2 = q * (128 * d) := by rw [hdq, pow_two]
      _ ≤ q * (16 * k * d) := Nat.mul_le_mul_left q haux
      _ = 8 * k * q * (2 * d) := by ring
  · apply le_trans _ hterm
    have hh := Nat.pow_le_pow_right (show 0 < 1 + m by omega) hq1
    rw [pow_one] at hh
    omega
  · rw [← hm]
    have htr := (Nat.pow_le_pow_right (show 0 < 1 + m by omega)
      (show 4 * d ≤ q by omega)).trans hterm
    calc
      _ ≤ l * l ^ 2 := Nat.mul_le_mul hld htr
      _ = l ^ 3 := by ring
      _ ≤ l ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)

/-- The lower-bound threshold is exactly 2^(k q² / 2). -/
theorem threshold (hk : 128 ≤ k) (hq : q = 2 ^ k)
    (hd : d = q / 128) (hl : l = 2 ^ (8 * k * q)) :
    l ^ (8 * d) = 2 ^ (k * q ^ 2 / 2) := by
  rw [hl, ← pow_mul]
  have hqd : 128 * d = q := by rw [hd]; exact quota hk hq
  congr 1
  symm
  apply Nat.div_eq_of_eq_mul_left (by decide)
  calc
    k * q ^ 2 = k * q * (128 * d) := by rw [hqd]; ring
    _ = _ := by ring

/-- The factor 3 N for the three coordinatewise inequalities is absorbed,
even after adding any fixed polynomial in the size of the ground set. -/
theorem superpoly {a N : ℕ} (hk : 40004 * (a + 1) ≤ k) (hq : q = 2 ^ k)
    (hN : N ≤ 2 ^ (20000 * k * q)) (hd : d = q / 128) (hl : l = 2 ^ (8 * k * q)) :
    N ^ a + 3 * N ≤ l ^ (8 * d) := by
  have hkq : k < q := by rw [hq]; exact Nat.lt_pow_self (by decide)
  have hk1 : 0 < k := by omega
  have hq1 : 0 < q := by omega
  have hprod : 1 ≤ k * q := Nat.mul_pos hk1 hq1
  let U := 2 ^ (20000 * k * q)
  have hp : 0 < U := Nat.pow_pos (by decide)
  have h1 : N ^ a ≤ U ^ (a+1) :=
    (Nat.pow_le_pow_left hN a).trans (Nat.pow_le_pow_right hp (by omega))
  have h2 : N ≤ U ^ (a+1) := by
    have hu := Nat.pow_le_pow_right hp (show 1 ≤ a+1 by omega)
    rw [pow_one] at hu
    exact hN.trans hu
  rw [threshold (by omega) hq hd hl]
  calc
    _ ≤ 4 * U ^ (a+1) := by omega
    _ = 2 ^ (2 + 20000 * k * q * (a+1)) := by
      unfold U
      rw [← pow_mul, pow_add, show (2:ℕ)^2 = 4 by decide]
    _ ≤ 2 ^ (k * q ^ 2 / 2) := by
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      calc
        _ = 4 + 40000 * (a+1) * (k*q) := by ring
        _ ≤ 4 * (k*q) + 40000 * (a+1) * (k*q) := by omega
        _ = (4 + 40000 * (a+1)) * (k*q) := by rw [add_mul]
        _ ≤ q * (k*q) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring

section Ground
variable {E B : Type} [Fintype E] [Fintype B]

/-- Logarithmic size bounds for the explicit ground set. -/
theorem ground_bounds (hk : 128 ≤ k) (hq : q = 2 ^ k)
    (hE : Fintype.card E = q ^ 2) (hB : Fintype.card B = 1024 * k * q) :
    2 ^ (k * q) ≤ Fintype.card (Binary021.Ground E B) ∧
    Fintype.card (Binary021.Ground E B) ≤ 2 ^ (20000 * k * q) := by
  have hkq : k < q := by rw [hq]; exact Nat.lt_pow_self (by decide)
  have hq1 : 0 < q := by omega
  have hk1 : 0 < k := by omega
  have hp : 0 < k * q := Nat.mul_pos hk1 hq1
  have hk' : k ≤ k * q := Nat.le_mul_of_pos_right _ hq1
  constructor
  · have hcard : 17 ≤ Fintype.card E := by
      rw [hE, pow_two]
      exact le_trans (by omega : 17 ≤ q) (Nat.le_mul_of_pos_right q hq1)
    apply le_trans _ (Binary021.size_lower E B hcard)
    rw [hB, Nat.mul_assoc 1024]
    have hlt : 2 ^ (k * q) < 2 ^ (17 * (1024 * (k * q))) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · apply (Binary021.size_upper E B).trans
    rw [hE, hB]
    have hpow : q ^ 2 = 2 ^ (k * 2) := by rw [hq, pow_mul]
    rw [hpow, ← pow_add, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_assoc 1024, Nat.mul_assoc 20000]
    omega

/-- Direct polynomial domination for the simple binary ground set. -/
theorem ground_superpoly {a : ℕ} (hk : 40004 * (a + 1) ≤ k) (hq : q = 2 ^ k)
    (hE : Fintype.card E = q ^ 2) (hB : Fintype.card B = 1024 * k * q)
    (hd : d = q / 128) (hl : l = 2 ^ (8 * k * q)) :
    Fintype.card (Binary021.Ground E B) ^ a +
      3 * Fintype.card (Binary021.Ground E B) ≤ l ^ (8 * d) :=
  superpoly hk hq (ground_bounds (by omega) hq hE hB).2 hd hl

end Ground
end Params021
