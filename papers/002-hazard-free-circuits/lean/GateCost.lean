import GateStream

/-! A logarithmic field width and a common single-exponential bound
on source scans and conversion of gate addresses to a bit string. -/
namespace Hazard.Build.Direct.Flat.Format

def bits (n l : ℕ) := len (n+l)

theorem room (n l : ℕ) : n+l < 2 ^ bits n l :=
  lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

def maxBits (d n k s : ℕ) := d*k + d*len n + len s + len n + 1

theorem width_le (d n k s l : ℕ) (h : l ≤ 2^(d*k)*(n+1)^d*(s+1)) :
    bits n l ≤ maxBits d n k s := by
  have E (x : ℕ) : x+1 < 2^len x := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  let M := 2^(d*k) * (2^len n)^d * 2^len s
  have hM : l ≤ M := h.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (E n).le _)) (E s).le)
  have one : 1 ≤ M := by change 0 < M; unfold M; positivity
  have J : n+l+1 < 2^maxBits d n k s := by
    unfold maxBits
    rw [pow_succ,pow_add _ _ (len n),pow_add _ _ (len s),pow_add, mul_comm d (len n),pow_mul _ (len n)]
    change n+l+1 < M * 2^len n * 2
    have H := Nat.mul_le_mul_right (2^len n) one
    have := E n
    have L := Nat.mul_le_mul_left M (show 1 ≤ 2^len n by omega)
    omega
  exact Nat.log_lt_of_lt_pow (by omega) J

def Under (b x a : ℕ) := x ≤ b^a
variable {b x y a d : ℕ}

theorem Under.prod (h : Under b x a) (g : Under b y d) : Under b (x*y) (a+d) := by
  unfold Under at *
  rw [pow_add]
  exact Nat.mul_le_mul h g

theorem Under.plus (h : Under b x a) (g : Under b y d) (hb : 2 ≤ b) :
    Under b (x+y) (a+d+1) := by
  unfold Under at *
  have hx := h.trans (Nat.pow_le_pow_right (by omega) (by omega : a ≤ a+d))
  have hy := g.trans (Nat.pow_le_pow_right (by omega) (by omega : d ≤ a+d))
  rw [pow_succ]
  exact (show x+y ≤ b^(a+d)*2 by omega).trans (Nat.mul_le_mul_left _ hb)

theorem Under.sub (h : Under b x a) (g : y ≤ x) : Under b y a := g.trans h

theorem literal (hb : 2 ≤ b) (x : ℕ) : Under b x x :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb _)

def scale (n k s : ℕ) := 2^k*(n+s+1)

theorem scale_bound (c n k s r : ℕ) (v : ℕ)
    (h : v ≤ 2^(c*k)*(n+1)^c*(s+1)^r) : Under (scale n k s) v (c+r) := by
  unfold Under
  rw [pow_add]
  refine h.trans (Nat.mul_le_mul ?_ ?_)
  · unfold scale
    rw [mul_pow,← pow_mul,mul_comm k c]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · apply Nat.pow_le_pow_left
    exact (show s+1 ≤ n+s+1 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))

def power (c d : ℕ) :=
  let a := 1+(d+1)+1
  let digit := (a+2+1)+(2+a+2+1)+1+1
  let word := 2+digit+3+1
  let serial := (d+1)+(word+1+1)+1+1
  (c+2)+serial+1

theorem combined (c d n k s l scans fee : ℕ) (hk : 1 ≤ k)
    (h : l ≤ 2^(d*k)*(n+1)^d*(s+1))
    (lim : scans ≤ 2^(c*k)*(n+1)^c*(s+1)^2)
    (cost : fee ≤ l*(wordCost (bits n l) (n+l)+1)+1) :
    scans+fee ≤ 2^(power c d*k)*(n+s+1)^power c d := by
  let b := scale n k s
  have two : 2 ≤ b := by
    exact (show 2 ≤ 2^k from (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) hk)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have small : Under b n 1 := by
    unfold Under
    rw [pow_one]
    exact (show n ≤ n+s+1 by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have lines := scale_bound d n k s 1 l (by simpa using h)
  have size := small.plus lines two
  have w := (size.plus (literal two 2) two).sub
    (show bits n l ≤ n+l+2 from Nat.succ_le_succ (Nat.log_le_self _ _))
  have unit := literal two 1
  have digit := ((w.prod (((literal two 2).prod size).plus (literal two 2) two)).plus unit two)
  have word := ((literal two 2).prod digit).plus (literal two 3) two
  have serial := ((lines.prod (word.plus unit two)).plus unit two).sub cost
  have H : Under b (scans+fee) (power c d) := (scale_bound c n k s 2 scans lim).plus serial two
  unfold Under at H
  dsimp only [b,scale] at H
  rwa [mul_pow,← pow_mul,mul_comm k] at H

#print axioms combined

end Hazard.Build.Direct.Flat.Format
