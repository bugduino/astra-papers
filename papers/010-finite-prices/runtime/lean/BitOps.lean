import BitDiv
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096


def operate (o : Op) (x y : Word) : Result :=
  match o with
  | .plus => ⟨plus x y,scan x y⟩
  | .minus => ⟨(diff x y).1,scan x y⟩
  | .times => mulPass x y
  | .divide => let v := divide x y; ⟨v.q,v.ticks⟩
  | .rem => let v := divide x y; ⟨v.r,v.ticks⟩
  | .leq => ⟨if (diff y x).2 then [] else [true],scan x y⟩
  | .log => countBits x.tail
  | .choose => ⟨if x.isEmpty then [] else y,scan x y⟩

theorem operate_ok (o : Op) (x y : ℕ) :
    (operate o (encode x) (encode y)).out = encode (o.apply x y) := by
  cases o
  · exact plus_ok _ _
  · exact congrArg Prod.fst (diff_ok ..)
  · exact mul_ok _ _
  · exact (divide_ok ..).1
  · exact (divide_ok ..).2
  · by_cases h : x ≤ y
    · simp [operate,diff_ok,Op.apply,h,Nat.not_lt_of_le h]
    · simp [operate,diff_ok,Op.apply,h,Nat.lt_of_not_ge h]
  · have e : (encode x).tail.length = Nat.log 2 x := by
      rw [List.length_tail,len]; split
      · subst x; simp
      · simp [width]
    exact (count_ok _).trans (congrArg encode e)
  · by_cases h : x = 0 <;> simp [operate,zeros,Op.apply,h]

lemma operate_cost (o : Op) (x y : ℕ) :
    (operate o (encode x) (encode y)).ticks ≤ 8*(width x+width y+1)^2 := by
  have t := scan_cost x y
  have h := length_le x
  have z : scan (encode x) (encode y) ≤ 8*(width x+width y+1)^2 := by nlinarith
  have a := (mul_cost (encode x) y).trans (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.mul_le_mul_left 4 t))
  have b := (divide_cost (encode x) y).trans (Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.mul_le_mul_left 6 t))
  have m : (encode x).tail.length ≤ width x := by rw [List.length_tail]; omega
  have l := (count_cost (encode x).tail).trans (Nat.mul_le_mul (Nat.add_le_add_right m 1)
    (Nat.add_le_add_right m 4))
  have f : (mulPass (encode x) (encode y)).ticks ≤ 8*(width x+width y+1)^2 :=
    a.trans (by nlinarith)
  have g : (divide (encode x) (encode y)).ticks ≤ 8*(width x+width y+1)^2 :=
    b.trans (by nlinarith)
  have j : (countBits (encode x).tail).ticks ≤ 8*(width x+width y+1)^2 :=
    l.trans (by nlinarith)
  cases o <;> simp only [operate] <;> assumption

def allowance (N : ℕ) := 8*(N+N+1)^2
/-- Each call invokes a fixed binary routine and fits in one arithmetic
    time slot. The result and the check are computed entirely on bit strings. -/
structure Call (N : ℕ) (o : Op) (x y r : Word) : Prop where
  out : (operate o x y).out = r
  cost : (operate o x y).ticks ≤ allowance N
theorem call {x y N : ℕ} (o : Op) (hx : width x ≤ N) (hy : width y ≤ N) :
    Call N o (encode x) (encode y) (encode (o.apply x y)) :=
  ⟨operate_ok o x y,(operate_cost o x y).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.succ_le_succ (Nat.add_le_add hx hy)) 2))⟩
end PriceTime.Binary
