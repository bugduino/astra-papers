import HazardFPT

/-!
# An explicit growth estimate for the overhead in Study 002, Theorem 2

The numerical factor in Hazard.compile multiplies 2s+1. The manuscript's
factor C(k) multiplies s+1. The two overhead functions differ by a factor
of two. All estimates here hold for every natural k, including zero.
-/

namespace Hazard

/-- The displayed formula for C(k) in Section 4. -/
theorem factor_formula (k : ℕ) :
    2 * factor k =
      let q := k * (4*k+4)
      38 * 3^(2*k+1+q) * (2^(2*k)+2)^2 * q.factorial * 2^(1+q) := by
  dsimp only [factor, qexp]
  rw [pow_add 3 (2*k+1)]
  ring

/-- A concrete exponential bound using the integer binary logarithm. -/
theorem factor_growth (k : ℕ) :
    2 * factor k ≤ 2 ^ (28 * (k+1)^2 * (Nat.log 2 (k+2) + 1)) := by
  let L := Nat.log 2 (k+2) + 1
  let q := k * (4*k+4)
  have hL : 1 ≤ L := Nat.succ_pos _
  have hn : k+1 ≤ 2^L := by
    have h : k+2 < 2^L := Nat.lt_pow_succ_log_self (by decide) _
    omega
  have hq : q ≤ 4 * (k+1)^2 := by
    dsimp only [q]
    nlinarith
  have hq' : q ≤ 2^(2+2*L) := by
    calc
      _ ≤ 4 * (k+1)^2 := hq
      _ ≤ 4 * (2^L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
      _ = _ := by rw [pow_add 2 2 (2*L), mul_comm 2 L, pow_mul, show (2:ℕ)^2 = 4 by decide]
  have hfac : q.factorial ≤ (2^(2+2*L))^q :=
    (Nat.factorial_le_pow q).trans (Nat.pow_le_pow_left hq' q)
  have hc : 2^(2*k)+2 ≤ 2^(2*k+2) := by
    have hu := pow_pos (by decide : (0:ℕ) < 2) (2*k)
    rw [pow_add 2 (2*k)]
    omega
  have he : 6 + 2*(2*k+1+q) + (2*k+2)*2 + (2+2*L)*q + (1+q) ≤
      28 * (k+1)^2 * L := by
    have hsmall : 13 + 8*k + 5*q ≤ 20 * (k+1)^2 := by
      dsimp only [q]
      nlinarith
    nlinarith [Nat.mul_le_mul_right L hq, Nat.mul_le_mul_left ((k+1)^2) hL]
  rw [factor_formula]
  change 38 * 3^(2*k+1+q) * (2^(2*k)+2)^2 * q.factorial * 2^(1+q) ≤ _
  calc
    _ ≤ 2^6 * (2^2)^(2*k+1+q) * (2^(2*k+2))^2 * (2^(2+2*L))^q * 2^(1+q) := by
      gcongr
      · decide
      · decide
    _ = 2^(6 + 2*(2*k+1+q) + (2*k+2)*2 + (2+2*L)*q + (1+q)) := by
      simp only [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he

#print axioms Hazard.factor_formula
#print axioms Hazard.factor_growth

end Hazard
