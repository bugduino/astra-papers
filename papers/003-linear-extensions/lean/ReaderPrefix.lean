import ReaderSquare

/-! The prefix determines the instance length. The only other size in
the control is the number of rounds left in the two nested scans. -/
namespace Study003.Feed.Reader
open Sweep Register Tape
variable {p : Study003.Stacks.Checker} {t : ℕ} {a : Bits}

theorem instanceBits (xs : Bits) {w r x ys : Bits}
    (h : From p .row (stock p [] w r (xs.reverse ++ x) []) ys t a) :
    From p .test (stock p (ones xs.length) w r x []) (xs ++ ys) (t+2*xs.length+1) a := by
  induction xs generalizing x with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero,List.nil_append]
    exact work rfl rfl rfl h
  | cons b xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,ones_more,List.cons_append,
      show t+2*(xs.length+1)+1 = t+2*xs.length+1+1+1 by omega]
    refine work rfl rfl (q:=.getX) (x:=stock p (ones xs.length) w r x []) ?_ ?_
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

theorem lengthBits (m n : ℕ) {u : Bits}
    (h : From p .test (stock p (ones (m+n)) (ones (m+n+1)) (ones (m+n+1)) [] []) u t a) :
    From p .prefixOnes (stock p (ones m) [] [] [] []) (ones n ++ false::u) (t+n+1) a := by
  induction n generalizing m with
  | zero =>
    simp only [add_zero,ones_more] at h
    rw [show t+0+1 = t+1 by omega]
    refine read false rfl rfl ?_ h
    refine Prod.ext rfl ?_
    funext i
    rcases i with (i | i)
    · cases i <;> rfl
    · rfl
  | succ n ih =>
    rw [show m+(n+1) = m+1+n by omega] at h
    rw [ones_more n,List.cons_append,show t+(n+1)+1 = t+n+1+1 by omega]
    refine read true rfl rfl ?_ (ih (m+1) h)
    rw [ones_more]
    refine Prod.ext rfl ?_
    funext i
    rcases i with (i | i)
    · cases i <;> rfl
    · rfl

def duration (n r : ℕ) := r+2+2+(n+1)*(2*(n+1)+2)+2*n+1+n+1

theorem duration_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun n => duration n (f n)) := by
  have w := Poly.id.add (.const 1)
  have s := w.mul (((Poly.const 2).mul w).add (.const 2))
  exact ((((((h.add (.const 2)).add (.const 2)).add s).add
    ((Poly.const 2).mul Poly.id)).add (.const 1)).add Poly.id).add (.const 1)

theorem load {xs ys : Bits} (len : ys.length = Language.coins xs.length)
    (h : p.Runs (Study003.Stacks.encode (xs.reverse,ys.reverse)) t (fun _ => a)) :
    From p (machine p).start (fun _ => []) (input xs ys) (duration xs.length t) a := by
  obtain ⟨us,b,eq⟩ : ∃ us b, ys = us ++ [b] := by
    cases ys using List.reverseRecOn with
    | nil => simp [Language.coins] at len
    | append_singleton us b => exact ⟨_,_,rfl⟩
  subst ys
  simp only [List.length_append,List.length_singleton,Language.coins,Uniform.width,
    Nat.add_left_cancel_iff,Nat.add_right_cancel_iff] at len
  rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at h
  have H := rows (x:=xs.reverse) (y:=[]) (xs.length+1) (xs.length+1) us len
    (finish (w:=ones (xs.length+1)) (b:=b) (by rw [List.append_nil]; exact install h))
  have K := instanceBits (x:=[]) xs (by rw [List.append_nil]; exact H)
  have J := lengthBits 0 xs.length (by simp only [zero_add]; exact K)
  have startEmpty : stock p (ones 0) [] [] [] [] = fun _ => [] := by
    funext i
    rcases i with (i | i)
    · cases i <;> rfl
    · rfl
  rw [startEmpty] at J
  exact J

end Study003.Feed.Reader
