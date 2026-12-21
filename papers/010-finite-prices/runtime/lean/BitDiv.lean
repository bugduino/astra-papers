import BitLong
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

structure Division where
  q : Word
  r : Word
  ticks : ℕ

/-- Schoolbook binary division. The recursive return retains the high
    quotient bits and the current remainder. Borrow selects the next bit. -/
def divide : Word → Word → Division
 | [],y => ⟨[],[],scan [] y⟩
 | b::t,y =>
   let p := divide t y
   let x := push b p.r
   let d := diff x y
   let keep := d.2 || y.isEmpty
   ⟨push (!keep) p.q,if keep then x else d.1,p.ticks + 2 * scan x y + 1⟩

lemma divstep (n y : ℕ) (b : Bool) (hy : 0 < y) :
    let r := 2*(n%y)+b.toNat
    let x := 2*n+b.toNat
    (r < y → x/y = 2*(n/y) ∧ x%y = r) ∧
    (¬r < y → x/y = 2*(n/y)+1 ∧ x%y = r-y) := by
  dsimp only
  have hn := Nat.mod_add_div n y
  have hm := Nat.mod_lt n hy
  have := bool_le b
  constructor
  · intro h; apply (Nat.div_mod_unique hy).mpr; rw [←mul_assoc,mul_comm y 2,mul_assoc]
    exact ⟨by omega,h⟩
  · intro h; apply (Nat.div_mod_unique hy).mpr; rw [mul_add,mul_one,←mul_assoc,mul_comm y 2,mul_assoc]
    constructor <;> omega
lemma divide_val (x : Word) (y : ℕ) :
    (divide x (encode y)).q = encode (value x / y) ∧
    (divide x (encode y)).r = encode (value x % y) := by
  induction x with
  | nil => simp [divide,value]
  | cons b x ih =>
    simp only [divide,ih.1,ih.2,pack,diff_ok,value]
    by_cases h : y = 0
    · simp [h]
    · have e := Bool.eq_false_iff.mpr (mt (zeros _).mp h)
      have a := divstep (value x) y b (by omega)
      by_cases z : 2*(value x%y)+b.toNat < y
      · simp [z,e,(a.1 z).1,(a.1 z).2]
      · simp [z,e,(a.2 z).1,(a.2 z).2]
lemma divide_ok (x y : ℕ) :
    (divide (encode x) (encode y)).q = encode (x/y) ∧
    (divide (encode x) (encode y)).r = encode (x%y) := by simpa using divide_val (encode x) y
lemma divide_cost (x : Word) (y : ℕ) :
    (divide x (encode y)).ticks ≤ (x.length+1)*(6*scan x (encode y)) := by
  induction x with
  | nil => simp [divide]; omega
  | cons b x ih =>
    simp only [divide,(divide_val x y).2,List.length_cons]
    have w := push_len (encode (value x%y)) b
    have z := encoded_size ((Nat.mod_le (value x) y).trans (val_small x).le)
    have q := Nat.mul_le_mul_left (x.length+1)
      (show 6*scan x (encode y) ≤ 6*scan (b::x) (encode y) by simp [scan])
    rw [Nat.succ_mul (x.length+1)]
    unfold scan at *; simp only [List.length_cons] at *; omega
end PriceTime.Binary
