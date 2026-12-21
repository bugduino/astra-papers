import BitPass
import Mathlib.Tactic.Linarith
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

lemma val_small (x : Word) : value x < 2 ^ x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [value,List.length_cons,pow_succ]
    have := bool_le b
    omega
lemma encoded_size {n d : ℕ} (h : n ≤ 2^d) : (encode n).length ≤ d+1 :=
  (length_le _).trans (width_le h)

structure Result where
  out : Word
  ticks : ℕ

/-- Shift and add, reading the multiplicand one bit at a time. -/
def mulPass : Word → Word → Result
 | [],y => ⟨[],scan [] y⟩
 | b::t,y =>
   let p := mulPass t y
   let x := push false p.out
   ⟨plus x (if b then y else []), p.ticks + scan x y + 1⟩
lemma mul_val (x : Word) (y : ℕ) :
    (mulPass x (encode y)).out = encode (value x * y) := by
  induction x with
  | nil => simp [mulPass,value]
  | cons b x ih =>
    simp only [mulPass,ih,pack,value]
    cases b
    · simp [show ∀ z, plus (encode z) [] = encode z from fun z => by
        simpa using plus_ok z 0,mul_assoc]
    · simp [add_mul,mul_assoc]
lemma mul_ok (x y : ℕ) :
    (mulPass (encode x) (encode y)).out = encode (x*y) := by
  rw [mul_val, value_encode]
lemma push_len (x : Word) (b : Bool) : (push b x).length ≤ x.length+1 := by
  unfold push; split <;> simp
lemma mul_cost (x : Word) (y : ℕ) :
    (mulPass x (encode y)).ticks ≤ (x.length+1)*(4*scan x (encode y)) := by
  induction x with
  | nil => simp [mulPass]; omega
  | cons b x ih =>
    simp only [mulPass,mul_val]
    have w := push_len (encode (value x*y)) false
    have t : value x*y ≤ 2^(x.length+(encode y).length) := by
      rw [pow_add]
      exact Nat.mul_le_mul (val_small x).le (by simpa using (val_small (encode y)).le)
    have z := encoded_size t
    have q := Nat.mul_le_mul_left (x.length+1)
      (show 4*scan x (encode y) ≤ 4*scan (b::x) (encode y) by simp [scan])
    simp only [List.length_cons]
    rw [Nat.succ_mul]
    unfold scan at *; simp only [List.length_cons] at *; omega

/-- Compute the number of bits above the low bit, using a binary counter. -/
def countBits : Word → Result
 | [] => ⟨[],1⟩
 | _::t =>
   let p := countBits t
   ⟨plus p.out [true],p.ticks+scan p.out [true]+1⟩
lemma count_ok (x : Word) : (countBits x).out = encode x.length := by
  induction x with
  | nil => simp [countBits]
  | cons b x ih =>
    simp only [countBits,ih,List.length_cons]
    exact (by simpa using plus_ok x.length 1)
lemma count_cost (x : Word) : (countBits x).ticks ≤ (x.length+1)*(x.length+4) := by
  induction x with
  | nil => decide
  | cons b x ih =>
    simp only [countBits,scan,count_ok,List.length_cons,List.length_nil]
    have h := length_le x.length
    unfold width at h
    have := Nat.log_le_self 2 x.length
    nlinarith
end PriceTime.Binary
