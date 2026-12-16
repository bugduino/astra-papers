import ResolverNames

/-! A bound in terms of block width alone. This is a count of the
operations charged in the public action. -/
namespace Hazard.Build.Resolver

private def Within (b x a : ℕ) := x ≤ 2^(a*(b+1))

namespace Within
variable {b x y a c : ℕ}

private theorem higher (h : Within b x a) (l : a ≤ c) : Within b x c :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right _ l))

private theorem mul (h : Within b x a) (l : Within b y c) : Within b (x*y) (a+c) := by
  unfold Within
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul h l

private theorem add (h : Within b x a) (l : Within b y c) : Within b (x+y) (max a c+1) := by
  have hx := h.higher (le_max_left a c)
  have hy := l.higher (le_max_right a c)
  unfold Within at *
  apply (Nat.add_le_add hx hy).trans
  rw [← Nat.mul_two,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul,one_mul]
  omega

private theorem const (b : ℕ) (l : x ≤ 2^a) : Within b x a :=
  l.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.succ_pos b)))

private theorem width (b : ℕ) : Within b (b+1) 1 := by
  unfold Within
  rw [one_mul]
  exact (Nat.lt_two_pow_self (n:=b+1)).le

private theorem power (h : Within b x a) (d : ℕ) : Within b (x^d) (a*d) := by
  unfold Within at *
  rw [Nat.mul_right_comm, pow_mul]
  exact Nat.pow_le_pow_left h _

private theorem loop (h : Within b x a) (l : Within b y c) :
    Within b (Expr.loop x y) (a+(max c 0+1)+1) := by
  have one := const b (by decide : 1 ≤ 2^0)
  exact ((h.mul (l.add one)).add one).higher (by simp)

end Within

open Within in
theorem action_bound (b : ℕ) : actionTime b ≤ 2^(56*(b+1)) := by
  have one := const b (by decide : 1 ≤ 2^0)
  have two := const b (by decide : 2 ≤ 2^1)
  have three := const b (by decide : 3 ≤ 2^2)
  have four := const b (by decide : 4 ≤ 2^2)
  have eight := const b (by decide : 8 ≤ 2^3)
  have w := Within.width b
  have k : Within b b 1 := Nat.le_trans (Nat.le_succ b) w
  have q : Within b (2^(b+1)) 1 := by simp [Within]
  have z : Within b (2^(17*(b+1))) 17 := le_rfl
  have slots := two.mul w
  norm_num [max_def] at slots
  have curve := slots.loop ((one.add (slots.loop eight)).add one)
  norm_num [max_def] at curve
  have mark := q.loop ((w.power 2).loop curve)
  norm_num [max_def] at mark
  have d := (two.mul (w.power 3)).add one
  norm_num [max_def] at d
  have coeff := d.loop ((two.mul d).add three)
  norm_num [max_def] at coeff
  have valid := k.loop (((coeff.add mark).add one).add one)
  norm_num [max_def] at valid
  have side := k.loop (((coeff.add coeff).add three).add one)
  norm_num [max_def] at side
  have visit := ((mark.add side).add side).add four
  norm_num [max_def] at visit
  have order := ((const b (by decide : 32 ≤ 2^5)).mul (w.power 5)).mul z
  norm_num [max_def] at order
  have check := ((valid.add valid).add (order.loop visit)).add two
  norm_num [max_def] at check
  have bill := (check.add (w.mul curve)).add one
  norm_num [max_def] at bill
  change Within b (actionTime b) 56
  unfold actionTime searchTime validityTime visitTime sideTime Expr.curveTime Expr.coeffTime
  norm_num
  exact bill

end Hazard.Build.Resolver
