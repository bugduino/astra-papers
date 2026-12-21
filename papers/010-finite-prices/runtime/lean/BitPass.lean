import BitStacks
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

lemma bool_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
lemma add_ok (x y : ℕ) (c : Bool) :
    (ripple false (encode x) (encode y) c).1 = encode (x+y+c.toNat) := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := h
    rw [ripple,dif_pos ⟨enc0,enc0⟩]
    cases c <;> simp [push]
  have e : ¬(encode x = [] ∧ encode y = []) := by simpa using h
  rw [ripple,dif_neg e]
  simp only [cut]
  let d := cell false (low (encode x)) (low (encode y)) c
  rw [add_ok (x/2) (y/2) d.2,pack]
  congr 1
  have b := cellAdd (low (encode x)) (low (encode y)) c
  rw [head,head] at b
  dsimp only [d]; omega
termination_by x+y
decreasing_by omega

def diff (x y : Word) (c : Bool := false) : Word × Bool :=
  let v := ripple true x y c
  (if v.2 then [] else v.1,v.2)
lemma sub_ok (x y : ℕ) (c : Bool) :
    (ripple true (encode x) (encode y) c).2 = decide (x < y + c.toNat) ∧
    (y+c.toNat ≤ x → (ripple true (encode x) (encode y) c).1 = encode (x-(y+c.toNat))) := by
  by_cases h : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := h
    rw [ripple,dif_pos ⟨enc0,enc0⟩]
    cases c <;> simp [push]
  have e : ¬(encode x = [] ∧ encode y = []) := by simpa using h
  rw [ripple,dif_neg e]
  simp only [cut]
  let d := cell true (low (encode x)) (low (encode y)) c
  obtain ⟨ih,t⟩ := sub_ok (x/2) (y/2) d.2
  have b := cellSub (low (encode x)) (low (encode y)) c
  rw [head,head] at b
  change d.1.toNat + y%2 + c.toNat = x%2 + 2*d.2.toNat at b
  have le := bool_le d.1
  have eq : x/2 < y/2+d.2.toNat ↔ x < y+c.toNat := by omega
  constructor
  · rw [ih]; exact decide_eq_decide.mpr eq
  · intro hn
    rw [t (by omega),pack]
    congr 1
    change 2*(x/2-(y/2+d.2.toNat))+d.1.toNat = _
    omega
termination_by x+y
decreasing_by omega

lemma diff_ok (x y : ℕ) :
    diff (encode x) (encode y) = (encode (x-y),decide (x < y)) := by
  have p := sub_ok x y false
  simp only [Bool.toNat_false,Nat.add_zero] at p
  unfold diff
  by_cases h : x < y
  · simp [p.1,h,Nat.sub_eq_zero_of_le h.le]
  · simp [p.1,h,p.2 (by omega)]

def plus (x y : Word) := (ripple false x y false).1
@[simp] lemma plus_ok (x y : ℕ) : plus (encode x) (encode y) = encode (x+y) :=
  add_ok _ _ false

/-- Upper clock for a ripple pass. Includes one copy of each operand,
    descent with a single cell per bit and reconstruction on return. -/
def scan (x y : Word) := x.length+y.length+1
lemma scan_step (x y : Word) (h : ¬(x=[] ∧ y=[])) :
    scan x.tail y.tail + 1 ≤ scan x y := by
  unfold scan; simp only [List.length_tail]
  simp only [← List.length_eq_zero_iff] at h; omega
lemma scan_cost (x y : ℕ) : scan (encode x) (encode y) ≤ width x+width y+1 :=
  Nat.succ_le_succ (Nat.add_le_add (length_le _) (length_le _))
end PriceTime.Binary
