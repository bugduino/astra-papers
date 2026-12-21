import BitBranch
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096


/-- External binary words use least significant bit first, padded to the
    advertised length. The internal representation drops high zeros. -/
def pad : ℕ → ℕ → Word
 | 0,_ => []
 | k+1,x => decide (x%2=1) :: pad k (x/2)
@[simp] lemma pad_length (k x : ℕ) : (pad k x).length = k := by
  induction k generalizing x <;> simp [pad, *]
lemma read_pad (k x : ℕ) (h : x < 2^k) : value (pad k x) = x := by
  induction k generalizing x with
  | zero => simp [pad,value] at *; omega
  | succ k ih =>
    rw [pow_succ] at h
    rw [pad,value,ih (x/2) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e] <;> omega
lemma pad_read (w : Word) : pad w.length (value w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,value,pad]
    have h := bool_le b
    rw [show (2*value w+b.toNat)/2 = value w by omega,ih]
    simp only [show (2*value w+b.toNat)%2 = b.toNat by omega]
    cases b <;> rfl
/-- Each length-k sequence is used exactly once, including all leading zeros. -/
def fairTape (k : ℕ) : Fin (2^k) ≃ {w : Word // w.length = k} where
  toFun i := ⟨pad k i.val,pad_length ..⟩
  invFun x := ⟨value x.val,by simpa only [x.property] using val_small x.val⟩
  left_inv i := Fin.ext (read_pad k _ i.isLt)
  right_inv x := Subtype.ext (by simpa only [x.property] using pad_read x.val)
def marks (n : ℕ) : Word := List.replicate n true
/-- Unary parser. These are separate, terminated input tapes. -/
inductive Count (N : ℕ) : Word → Word → ℕ → Prop
 | stop : Count N [] [] 1
 | more {t x y k} : Count N t x k → Call N .plus x [true] y →
    Count N (true::t) y (k+1)
lemma parse {N n : ℕ} (h : n+1 ≤ N) : Count N (marks n) (encode n) (n+1) := by
  induction n with
  | zero => rw [enc0]; exact .stop
  | succ n ih =>
    have w : width n ≤ N := (Nat.succ_le_succ (Nat.log_le_self _ _)).trans (by omega)
    rw [marks,List.replicate_succ]
    exact .more (ih (by omega)) (incr w)

/-- Read exactly the requested number of bits from the fair device.
    Zero terminates without a read. Otherwise decrement the bit stack,
    consuming one bit. Unwind with a normalized push. -/
inductive Take (N : ℕ) : Word → Word → Word → ℕ → Prop
 | stop : Take N [] [] [] 1
 | more {k j b t x m} : k ≠ [] → Call N .minus k [true] j → Take N j t x m →
    Take N k (b::t) (push b x) (m+1)
lemma consume {N : ℕ} (w : Word) (h : w.length+1 ≤ N) :
    Take N (encode w.length) w (encode (value w)) (w.length+1) := by
  induction w with
  | nil => simp only [List.length_nil,value,enc0]; exact .stop
  | cons b w ih =>
    have l := (Nat.succ_le_succ (Nat.log_le_self 2 (w.length+1))).trans h
    rw [List.length_cons,value,←pack]
    exact .more (by simp) (depthPop l) (ih (by simp at h; omega))
lemma fairInput {N k x : ℕ} (h : k+1 ≤ N) (t : x < 2^k) :
    Take N (encode k) (pad k x) (encode x) (k+1) := by
  have m := consume (N:=N) (pad k x) (by simpa)
  rwa [pad_length,read_pad k x t] at m
end PriceTime.Binary
