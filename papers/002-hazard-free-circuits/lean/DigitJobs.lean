import StateStream

/-! State transitions include both walks to decode a block and the
search for a new palette position. An update copies just the prefix
leading to the modified cell and shares the remaining suffix. -/
namespace Hazard.Build.Costed.First
open Fast Public Direct.Flat Direct Packing Emit Recolor BinaryField.Scan
variable {n k b a m : ℕ} {C U V : Type}

theorem seek_index {T : Type} (xs : List T) (j : ℕ) : (seek xs j).2 ≤ j+1 := by
  induction xs generalizing j with
  | nil => simp [seek]
  | cons y ys ih =>
    cases j with
    | zero => exact le_rfl
    | succ j => exact Nat.succ_le_succ (ih j)

def putDigit (v : ℕ) : Digits → ℕ → Job Digits
  | [],_ => ⟨[],1⟩
  | _::xs,0 => ⟨v::xs,2⟩
  | x::xs,j+1 =>
    let t := putDigit v xs j
    ⟨x::t.out,t.cost+2⟩

theorem put_ok (v : ℕ) (xs : Digits) (j : ℕ) :
    (putDigit v xs j).out = xs.set j v ∧ (putDigit v xs j).cost ≤ 2*j+2 := by
  induction xs generalizing j with
  | nil => simp [putDigit]
  | cons x xs ih =>
    cases j with
    | zero => exact ⟨rfl,le_rfl⟩
    | succ j =>
      simp only [putDigit,List.set_cons_succ,(ih j).1]
      exact ⟨trivial,by have := (ih j).2;omega⟩

def shadeAt (cs : List C) (start : C) (x : Digits) (i : Fin m) :=
  let v := seek x (i.val+2)
  let t := seek cs (v.1.getD 0)
  Job.mk (t.1.getD start) (v.2+t.2+4)

def digitTime (m b : ℕ) := m + palette b + 8

theorem shade_ok (cs : List C) (hc : cs.length ≤ palette b) (start : C) (x : Digits)
    (i : Fin m) (k : ℕ) :
    (shadeAt cs start x i).out = (decode cs start m k x).1 i ∧
    (shadeAt cs start x i).cost ≤ digitTime m b := by
  simp only [shadeAt,decode,codeAt,digitTime,(seek_eq x _).1,(seek_eq cs _).1]
  exact ⟨trivial,by
    have := seek_index x (i.val+2)
    have := (seek_eq cs (x[i.val+2]?.getD 0)).2
    omega⟩

def available (x : Digits) (k : ℕ) (v : Bool) :=
  let p := seek x (if v then 1 else 0)
  Job.mk (decide (0 < p.1.getD 0) && decide (0 < k)) (p.2+4)

theorem available_ok (cs : List C) (start : C) (x : Digits) (m k : ℕ) (v : Bool) :
    (available x k v).out = decide (0 < remaining (decode cs start m k x).2 v) ∧
    (available x k v).cost ≤ 6 := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [available,(seek_eq x _).1,remaining,decode,codeAt,lt_min_iff]
  · have := seek_index x (if v then 1 else 0)
    simp only [available]
    have L : (if v then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
    omega

def changeKey (p : Keys.Test C a) (cs : List C) (x : Digits)
    (i : Fin m) (u : C) (s : Bool) :=
  let v := findName p u cs
  let j := if s then 1 else 0
  let r := seek x j
  let g := putDigit v.out x (i.val+2)
  let h := putDigit (r.1.getD 0 - 1) g.out j
  Job.mk h.out (v.cost+r.2+g.cost+h.cost+5)

def changeTime (m a b : ℕ) := loop (palette b) a + 2*m+17

theorem change_ok [DecidableEq C] (p : Keys.Test C a) (cs : List C) (hc : cs.length ≤ palette b)
    (x : Digits) (i : Fin m) (u : C) (s : Bool) :
    (changeKey p cs x i u s).out = Direct.Flat.update x i.val (cs.idxOf u) s ∧
    (changeKey p cs x i u s).cost ≤ changeTime m a b := by
  have H := (findName_ok p u cs).2.trans (loop_le hc le_rfl)
  let j := if s then 1 else 0
  have L : j ≤ 1 := by unfold j; split <;> omega
  have R := seek_index x j
  have G := put_ok (cs.idxOf u) x (i.val+2)
  have W := put_ok (codeAt x j - 1) (x.set (i.val+2) (cs.idxOf u)) j
  simp only [changeKey,changeTime,Direct.Flat.update,codeAt,(findName_ok p u cs).1,
    (seek_eq x _).1,G.1,(put_ok _ _ _).1]
  unfold codeAt at W
  unfold j at R W L
  exact ⟨trivial,by have := G.2; have := W.2; omega⟩

#print axioms change_ok

end Hazard.Build.Costed.First
