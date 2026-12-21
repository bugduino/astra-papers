import Clock
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

abbrev Word := List Bool
def low (x : Word) : Bool := x.headD false
def push (b : Bool) (x : Word) : Word :=
  if b || !x.isEmpty then b :: x else []
def encode (n : ℕ) : Word :=
  if h : n = 0 then [] else (decide (n%2 = 1)) :: encode (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)
@[simp] lemma enc0 : encode 0 = [] := by rw [encode]; rfl
@[simp] lemma enc1 : encode 1 = [true] := by rw [encode]; simp
@[simp] lemma enc_empty {x : ℕ} : encode x = [] ↔ x = 0 := by
  rw [encode]; split <;> simp_all
lemma cut (x : ℕ) : (encode x).tail = encode (x/2) := by
  rw [encode]; split
  · subst x; simp
  · rfl
lemma head (x : ℕ) : (low (encode x)).toNat = x%2 := by
  rw [encode]; split
  · subst x; rfl
  · change (decide (x%2 = 1)).toNat = _
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> rw [h] <;> rfl
lemma zeros (x : ℕ) : (encode x).isEmpty = true ↔ x = 0 := by simp
lemma pack (x : ℕ) (b : Bool) :
    push b (encode x) = encode (2*x+b.toNat) := by
  conv_rhs => rw [encode]
  cases b
  · simp only [push,Bool.toNat_false,Nat.add_zero,Bool.false_or]
    by_cases h : x = 0
    · simp [h]
    · have a : (encode x).isEmpty = false := Bool.eq_false_iff.mpr (mt (zeros _).mp h)
      simp [a,h]
  · simp only [push,Bool.toNat_true,Bool.true_or,if_true,dif_neg (Nat.succ_ne_zero _)]
    simp [show (2*x+1)%2=1 by omega, show (2*x+1)/2=x by omega]
lemma len (x : ℕ) : (encode x).length = if x = 0 then 0 else width x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · simp [h]
    have a := ih (x/2) (Nat.div_lt_self (by omega) (by decide))
    rw [encode,dif_neg h,List.length_cons,a,if_neg h]
    unfold width
    rw [Nat.log_div_base]
    by_cases b : x/2 = 0
    · have : x = 1 := by omega
      simp [this]
    · rw [if_neg b, Nat.log_of_one_lt_of_le (b:=2) (n:=x) (by decide) (by omega)]
      omega
lemma length_le (x : ℕ) : (encode x).length ≤ width x := by rw [len]; split <;> omega
lemma shorter {x : ℕ} (h : x ≠ 0) : (encode (x/2)).length+1 = (encode x).length := by
  conv_rhs => rw [encode,dif_neg h]
  rfl
def value : Word → ℕ
 | [] => 0
 | b::t => 2 * value t + b.toNat
@[simp] lemma value_encode (x : ℕ) : value (encode x) = x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [encode]; split
    · subst x; rfl
    · rename_i h
      rw [value,ih (x/2) (Nat.div_lt_self (by omega) (by decide))]
      rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e] <;> omega

/-- Low output bit and outgoing carry (or borrow). This is a fixed Boolean table. -/
def cell (sub a b c : Bool) : Bool × Bool :=
  (xor (xor a b) c, ((if sub then !a else a) && (b || c)) || (b && c))
lemma cellAdd (a b c : Bool) :
    (cell false a b c).1.toNat + 2*(cell false a b c).2.toNat =
      a.toNat + b.toNat + c.toNat := by cases a <;> cases b <;> cases c <;> decide
lemma cellSub (a b c : Bool) :
    (cell true a b c).1.toNat + b.toNat + c.toNat =
      a.toNat + 2*(cell true a b c).2.toNat := by cases a <;> cases b <;> cases c <;> decide

/-- Consume one low bit of each operand, stacking one result bit and one
    return address. On unwinding, push the result bit onto the output. -/
def ripple (sub : Bool) (x y : Word) (c : Bool) : Word × Bool :=
  if _h : x = [] ∧ y = [] then (push c [], c)
  else
    let d := cell sub (low x) (low y) c
    let z := ripple sub x.tail y.tail d.2
    (push d.1 z.1,z.2)
termination_by x.length+y.length
decreasing_by
  simp only [List.length_tail]
  simp only [← List.length_eq_zero_iff] at _h
  omega
end PriceTime.Binary
