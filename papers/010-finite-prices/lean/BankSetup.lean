import BankScale
namespace Astra.Finite.Bank
noncomputable section
open Classical Finset CNF Cert
variable {i C : ℕ}

lemma jle (hi : 2^100 ≤ i) : j i ≤ 512*i := by
  have hh := Nat.log_lt_self 2 (show i ≠ 0 by omega)
  simp only [j,CNF.width,if_neg (show i ≠ 0 by omega)]
  omega

lemma many (hi : 2^100 ≤ i) : l i ≤ (2*j i).choose (j i) := by
  have hp : 0 < j i := by unfold j; omega
  apply le_of_mul_le_mul_left _ (show 0 < 2*j i by omega)
  rw [← Nat.centralBinom_eq_two_mul_choose]
  refine le_trans ?_ (Nat.four_pow_le_two_mul_self_mul_centralBinom _ hp)
  have he := Nat.pow_le_pow_left (CNF.width_ok i).le 8
  calc
    _ ≤ 2*(512*i)*(2^14*i*v i) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (jle hi))
    _ = 2^24*i^2*v i := by ring
    _ ≤ 2^80*(2^CNF.width i)^8*v i := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
        ((Nat.pow_le_pow_right (by omega : 0 < i) (show 2 ≤ 8 by decide)).trans he))
    _ = _ := by
      rw [j,add_assoc,pow_add,← v,mul_comm (v i),show (4:ℕ) = 2^2 by decide,
        ← pow_mul,← pow_mul,← pow_add]
      congr 2
      ring

lemma slots (_hi : 2^100 ≤ i) : 2^20*i^3*n i ≤ 3^j i := by
  have he := Nat.pow_le_pow_left (CNF.width_ok i).le 3
  rw [j,add_assoc,pow_add,← n,mul_comm (n i)]
  refine Nat.mul_le_mul_right _ ?_
  rw [pow_add]
  refine Nat.mul_le_mul (by decide) (he.trans ?_)
  rw [← pow_mul]
  exact (Nat.pow_le_pow_left (show 2 ≤ 3 by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

set_option exponentiation.threshold 2048 in
lemma radix (hi : 2^100 ≤ i) : 2^63*i^8*n i^2 ≤ 256^(200*i) := by
  refine (Nat.mul_le_mul_right _ (Scales.small (by omega : 0 < i)
    (Scales.polynomial_gap (by omega)) (by decide : 2^63 ≤ 2^256) (by decide : 8 ≤ 16))).trans ?_
  rw [n,pow_mul 3,← pow_mul (3^504), mul_comm i 2,pow_mul _ 2, ← mul_pow,pow_mul 256]
  exact Nat.pow_le_pow_left (by decide) _

set_option exponentiation.threshold 2048 in
lemma radix2 (i : ℕ) : 512^(200*i) ≤ n i * v i := by
  rw [n,v,pow_mul 3,pow_mul 4,← mul_pow,pow_mul 512]
  exact Nat.pow_le_pow_left (by decide) _

end
end Astra.Finite.Bank
