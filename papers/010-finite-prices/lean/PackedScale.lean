import BankCost
import BankGrowth
import CubeAll
namespace Astra.Finite.Packed
noncomputable section
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 4096
open Classical Finset Bank
variable {i : ℕ}

def ix (i : ℕ) := Nat.findGreatest (fun j => Fixed.M j ≤ 2^600*s i) (2^600*s i)
def M (i : ℕ) := Fixed.M (ix i)
def H (i : ℕ) := Fixed.dist (ix i)
def Z (i : ℕ) := H i/64
def K (i : ℕ) := i^4*n i
def R (i : ℕ) := 128*K i
def Y (i : ℕ) := H i/4/R i
def G (i : ℕ) := n i*R i
def L (i : ℕ) := 1008*i
def Q (i : ℕ) := 2*v i
def J (i : ℕ) := Nat.log 2 (1024*i)+1
def D (i : ℕ) := 4096*2^J i
def U (i : ℕ) := 2^626*i^9*n i^2
def F (i : ℕ) := 2^628*i^5*n i
def A (i : ℕ) := 2^20*n i
def V (i : ℕ) := 2^641*i^9*n i^3
def E (i : ℕ) := Q i*U i/M i + 1
def rare (i : ℕ) := 64*n i^3
def steps (i : ℕ) := M i/8

lemma mp (i) : 0 < M i := Nat.mul_pos (Nat.two_pow_pos _) (Fixed.pos _)
lemma count (i) : M i = 2^134*H i := rfl
lemma vpow (i) : 2^L i = v i := by
  rw [v,show (4:ℕ) = 2^2 by decide,← pow_mul]
  refine congrArg (fun n : ℕ => (2:ℕ)^n) ?_; unfold L; ring
lemma meter (hi : 2^100 ≤ i) : 2^516*s i ≤ M i ∧ M i ≤ 2^600*s i := by
  let p := fun j => Fixed.M j ≤ 2^600*s i
  have low (j : ℕ) : j ≤ Fixed.M j := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 134))
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by unfold Fixed.units; positivity))
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have base : Fixed.M 0 ≤ 2^600*s i := by
    have hu : Fixed.M 0 ≤ v i := by
      unfold Fixed.M Fixed.dist Fixed.units
      rw [mul_zero,pow_zero,one_mul,←pow_add,←vpow]
      exact Nat.pow_le_pow_right (by decide) (by unfold L; omega)
    have hv := Nat.le_mul_of_pos_left (v i)
      (Nat.mul_pos (pow_pos (by omega : 0 < i) 8) (pow_pos (np i) 2))
    unfold s; omega
  refine ⟨?_,Nat.findGreatest_spec (P:=p) (Nat.zero_le _) base⟩
  have top : ¬p (ix i+1) := by
    intro h
    have he : ix i+1 ≤ ix i := Nat.le_findGreatest (P:=p) ((low _).trans h) h
    omega
  have he : Fixed.M (ix i+1) = 2^84*M i := by
    unfold M Fixed.M Fixed.dist; rw [mul_add,mul_one,pow_add]; ring
  unfold p at top; rw [he] at top; omega
lemma enough (hi : 2^100 ≤ i) : 2^382*s i ≤ H i := by
  have hh := (meter hi).1
  rw [count] at hh
  omega
lemma heights (hi : 2^100 ≤ i) : 1024*i ≤ 2^J i ∧ 2^J i ≤ 2048*i := by
  constructor
  · exact (Nat.lt_pow_succ_log_self (by decide) _).le
  · rw [J,pow_succ']
    have := Nat.pow_log_le_self 2 (show 1024*i ≠ 0 by omega)
    omega
lemma s_n (hi : 0 < i) : n i^3 ≤ s i := by
  rw [s,mul_assoc]
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (pow_pos hi _))
  rw [pow_succ]; exact Nat.mul_le_mul_left _ (nv i)
lemma tower (hi : 2^100 ≤ i) : 2^629*i^9 ≤ 2^i := by
  have h := Nat.pow_le_pow_left hi 7
  have hh : 2^373 ≤ i^7 := (show 2^373 ≤ ((2:ℕ)^100)^7 from by decide).trans h
  refine le_trans ?_ (Scales.polynomial_gap (by omega))
  have hu := Nat.mul_le_mul_right (i^9) hh
  ring_nf at hu ⊢; omega
lemma radix (hi : 2^100 ≤ i) : 2^629*i^9*n i^2 ≤ 256^(200*i) := by
  refine (Nat.mul_le_mul_right _ (tower hi)).trans ?_
  rw [n,pow_mul 3,← pow_mul (3^504), mul_comm i 2,pow_mul _ 2, ← mul_pow,pow_mul 256]
  exact Nat.pow_le_pow_left (by decide) _
end
end Astra.Finite.Packed
