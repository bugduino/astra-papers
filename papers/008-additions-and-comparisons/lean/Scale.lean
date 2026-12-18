import Table
namespace Astra
noncomputable section
namespace Scales
variable {L T : ℕ}

lemma polynomial_gap (hl : 4096 ≤ L) : 2^256 * L^16 ≤ 2^L := by
  induction L,hl using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have hi : 4096*(n+1) ≤ 4097*n := by omega
    have hh : (n+1)^16 ≤ n^16*2 := by
      apply le_of_mul_le_mul_left _ (show (0:ℕ) < 4096^16 by positivity)
      calc
        _ = (4096*(n+1))^16 := (mul_pow _ _ _).symm
        _ ≤ (4097*n)^16 := Nat.pow_le_pow_left hi _
        _ = 4097^16*n^16 := mul_pow _ _ _
        _ ≤ (4096^16*2)*n^16 := Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    rw [pow_succ 2 n]
    exact (Nat.mul_le_mul_left _ hh).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ih)

def param (L T : ℕ) (hl : 0 < L) (ht : 0 < T) : Layout where
  r := 2^102 * L^6 * T^3
  q := 2^95 * L^6 * T^3
  m := 2^204 * L^10 * T^6
  w := L^2
  d := 8*L
  l := 2^72 * L^3 * T^2
  k := 2^38 * L^3 * T^2
  t := 2^136 * L^10 * T^4
  b := 2^100 * L^7 * T^2
  a := 2^6 * L * T^2
  v := 4096*L
  rp := by positivity
  wp := by positivity
  rect := by ring

def side (L T : ℕ) := 2^68 * L^4 * T^2
def g (L T : ℕ) := 2^99 * L^8 * T^4
def ell (L T : ℕ) := 2 * L * T^2
def u (L T : ℕ) := 2^202 * L^12 * T^6
def p (L T : ℕ) := 2^94 * L^6 * T^3
def e (L T : ℕ) := 2^78 * L^6 * T^3
def h (L T : ℕ) := 2^206 * L^9 * T^6
def c (L T : ℕ) := 2^136 * L^8 * T^4

lemma small (hl : 0 < L) (hg : 2^256*L^16 ≤ T) {b i : ℕ} (hb : b ≤ 2^256) (hi : i ≤ 16) :
    b*L^i ≤ T := (Nat.mul_le_mul hb (Nat.pow_le_pow_right hl hi)).trans hg

lemma entropy {M b k H : ℕ} (hT : T = 2^L) (ht : 2 ≤ T)
    (hm : M ≤ T^7) (hk : 3*k*2 ≤ T^3)
    (hv : (12*L)*(b*(3*k*(3*k))) ≤ M) (hH : H*L = 4*M) (hp : 3 ≤ M) :
    8 * ((M*T*(3*k*2)+1)^(b*(3*k*(3*k))) * 2^M) ≤ T^H := by
  have hb : M*T*(3*k*2)+1 ≤ T^12 := by
    have he := Nat.mul_le_mul (Nat.mul_le_mul_right T hm) hk
    have hf : 0 < T^11 := by positivity
    have hx := Nat.mul_le_mul_left (T^11) ht
    rw [show T^7*T*T^3 = T^11 by ring] at he
    rw [show T^12 = T^11*T by ring]
    omega
  calc
    _ ≤ 2^3 * (((2^L)^12)^(b*(3*k*(3*k))) * 2^M) := by
      rw [← hT]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _))
    _ ≤ T^H := by
      rw [hT,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_mul, Nat.mul_comm L H,hH,
          ← Nat.mul_assoc L 12,Nat.mul_comm L 12]
      exact Nat.pow_le_pow_right (by decide) (by omega)

lemma width {t k : ℕ} (hT : T = 2^L) (ht : 2 ≤ T) (hm : t ≤ T^5) (hk : 2*k ≤ T^3) :
    t*(2*k)*(2*t^100)^4 < 2^(4096*L) := by
  calc
    _ ≤ T^5*T^3*(T*(T^5)^100)^4 := Nat.mul_le_mul (Nat.mul_le_mul hm hk)
      (Nat.pow_le_pow_left (Nat.mul_le_mul ht (Nat.pow_le_pow_left hm _)) _)
    _ = T^2012 := by ring
    _ < T^4096 := Nat.pow_lt_pow_right (by omega) (by decide)
    _ = _ := by rw [hT,← pow_mul,Nat.mul_comm]

#print axioms entropy
#print axioms width
end Scales
end
end Astra
