import ReaderPlan

/-! Running the two counters, one row at a time. A read of false
pushes a symbol exactly as a read of true does. -/
namespace Study003.Feed.Reader
open Sweep Register
variable {p : Study003.Stacks.Checker} {t : ℕ} {a : Bits}

def ones (n : ℕ) := List.replicate n true

theorem ones_more (n : ℕ) : ones (n+1) = true :: ones n := List.replicate_succ

theorem finish {x y w : Bits} {b : Bool}
    (h : From p .setup (stock p [] [] [] x (b::y)) [] t a) :
    From p .row (stock p [] w [] x y) [b] (t+2) a := by
  refine work rfl rfl (q:=.extra) (x:=stock p [] w [] x y) rfl ?_
  refine read _ rfl rfl ?_ h
  refine Prod.ext rfl ?_
  funext i
  rcases i with (i | i)
  · cases i <;> rfl
  · rfl

theorem column (us : Bits) {x y w r v : Bits}
    (h : From p .row (stock p [] w r x (us.reverse ++ y)) v t a) :
    From p .column (stock p (ones us.length) w r x y) (us ++ v) (t+2*us.length+1) a := by
  induction us generalizing y with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero,List.nil_append]
    exact work rfl rfl rfl h
  | cons b us ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,ones_more,List.cons_append,
      show t+2*(us.length+1)+1 = t+2*us.length+1+1+1 by omega]
    refine work rfl rfl (q:=.getY) (x:=stock p (ones us.length) w r x y) ?_ ?_
    · refine Prod.ext rfl ?_
      funext i
      rcases i with (i | i)
      · cases i <;> rfl
      · rfl
    · refine read _ rfl rfl ?_ (ih h)
      refine Prod.ext rfl ?_
      funext i
      rcases i with (i | i)
      · cases i <;> rfl
      · rfl

theorem rows (n m : ℕ) (us : Bits) (len : us.length = n*m) {x y v : Bits}
    (h : From p .row (stock p [] (ones m) [] x (us.reverse ++ y)) v t a) :
    From p .row (stock p [] (ones m) (ones n) x y) (us ++ v) (t+n*(2*m+2)) a := by
  induction n generalizing us y with
  | zero =>
    have e : us = [] := List.length_eq_zero_iff.mp (by simpa using len)
    subst us
    simpa [ones] using h
  | succ n ih =>
    rw [Nat.succ_mul] at len
    let u := us.take m
    let r := us.drop m
    have hu : u.length = m := by simp [u,min_eq_left (show m ≤ us.length by omega)]
    have hr : r.length = n*m := by simp [r,len]
    have eq : us = u ++ r := (List.take_append_drop _ _).symm
    rw [eq,List.reverse_append,List.append_assoc] at h
    have H := column u (ih r hr h)
    rw [hu] at H
    rw [eq,List.append_assoc,ones_more,Nat.succ_mul,
      show t+(n*(2*m+2)+(2*m+2)) = t+n*(2*m+2)+2*m+1+1 by omega]
    refine work rfl rfl ?_ H
    refine Prod.ext rfl ?_
    funext i
    rcases i with (i | i)
    · cases i <;> rfl
    · rfl

end Study003.Feed.Reader
