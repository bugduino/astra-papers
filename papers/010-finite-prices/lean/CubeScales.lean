import FixedLaw
import Scale

namespace Astra.Finite.Cubic
noncomputable section
set_option exponentiation.threshold 2048
variable {i : ℕ}

def L (i : ℕ) := 28*i + 5040
def j (i : ℕ) := Nat.log 2 (L i) + 1
def s (i : ℕ) := 2^j i
def v (i : ℕ) := 2^(28*i + 4840)
def E (i : ℕ) := 2^(28*i + 4760 - 2*j i)
def M (i : ℕ) := 2^600*v i^3
def q (i : ℕ) := 2^201*v i
def R (i : ℕ) := 128*v i
def r (i : ℕ) := 2^360*v i^3
def z (i : ℕ) := 2^460*v i^3
def y (i : ℕ) := 2^455*v i^2
def t (i : ℕ) := 2^412*s i*v i^2
def b (i : ℕ) := 2^414*s i*v i
def a (i : ℕ) := 2^50*E i
def d (i : ℕ) := 4096*s i
def e (i : ℕ) := 8192*s i
def g (i : ℕ) := E i*R i
def u (i : ℕ) := 2^457*s i*E i*v i^2
def steps (i : ℕ) := 2^597*v i^3

lemma lp (i) : 4096 ≤ L i := by unfold L; omega
lemma sp (i) : 0 < s i := Nat.two_pow_pos _
lemma vp (i) : 0 < v i := Nat.two_pow_pos _
lemma ep (i) : 0 < E i := Nat.two_pow_pos _
lemma lower (i) : L i < s i := Nat.lt_pow_succ_log_self (by decide) _
lemma upper (i) : s i ≤ 2*L i := by
  rw [s,j,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by have := lp i; omega))
lemma ident (i) : 2^L i = 2^200*v i := by
  rw [v,← pow_add]; refine congrArg (fun n : ℕ => (2:ℕ)^n) ?_; unfold L; omega
lemma dist (i) : Fixed.dist i = 2^466*v i^3 := by
  unfold Fixed.dist Fixed.units v
  rw [← pow_mul,← pow_add,← pow_add]
  refine congrArg (fun n : ℕ => (2:ℕ)^n) ?_; omega
lemma card (i) : Fixed.M i = M i := by rw [Fixed.M,dist,M]; ring
lemma gap (i) : 2^80*s i^2 ≤ v i := by
  apply le_of_mul_le_mul_left _ (Nat.two_pow_pos 200)
  rw [←ident]
  have hl := lp i
  have hh : 2^26 ≤ L i^14 :=
    (show (2:ℕ)^26 ≤ 4096^14 by decide).trans (Nat.pow_le_pow_left hl _)
  calc
    _ ≤ 2^200*(2^80*(2*L i)^2) := by gcongr; exact upper i
    _ = 2^256 * (2^26 * L i^2) := by ring
    _ ≤ 2^256 * (L i^14 * L i^2) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact Scales.polynomial_gap hl
lemma ratio (i) : v i = 2^80*s i^2*E i := by
  have hh := gap i
  unfold v s at hh
  rw [← pow_mul,← pow_add] at hh
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  unfold v s E
  rw [← pow_mul,← pow_add,← pow_add]
  refine congrArg (fun n : ℕ => (2:ℕ)^n) ?_; omega
lemma logt (i) : 2^s i ≤ t i ∧ t i ≤ (2^s i)^5 := by
  have hs := sp i
  have hl := lp i
  have hu := lower i
  have hv : v i ≤ 2^s i := Nat.pow_le_pow_right (by decide) (by unfold L at hu; omega)
  constructor
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (upper i)
    rw [mul_comm 2,pow_mul,ident] at hh
    exact hh.trans (by unfold t; rw [mul_pow]; gcongr; omega)
  · have h1 : 2^412 ≤ 2^s i := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : s i ≤ 2^s i := (Nat.lt_two_pow_self).le
    refine (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.pow_le_pow_left hv 2)).trans ?_
    rw [←pow_two,←pow_add]
    exact Nat.pow_le_pow_right (by positivity) (by decide)
end
end Astra.Finite.Cubic
