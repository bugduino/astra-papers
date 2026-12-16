import GateInitial

/-! Address a cell relative to the head before a transition. A shift
may reach the written cell or an endpoint of the finite tape window. -/
namespace Study003.Stacks.Layout.Gate
open Fast
open Tape (Machine register Reg casesList atPos idx)
variable {s : ℕ}

def test (a : Fin s × Bool) (t : ℕ) : Fragment :=
  let v := Fragment.var (s+t)
  .both (.var a.1.val) (if a.2 then v else .inv v)

def valueAt (M : Machine s) (a : Fin s × Bool) (t i : ℕ) : Fragment :=
  let d := M.move a.1 a.2
  let j := i-s+d.toNat
  let k := (-d).toNat
  if i < s then .bit (decide (i = (M.next a.1 a.2).val))
  else if j = t+k then .bit (M.write a.1 a.2)
  else .var (s+min (j-k) (2*t))

def updates (M : Machine s) (t i : ℕ) : List (Fin s × Bool) → Fragment
  | [] => .bit true
  | a::as => .both (.inv (.both (test a t) (.inv (valueAt M a t i)))) (updates M t i as)

def regNum (s t : ℕ) (j : Reg s t) := (register s t j).val

theorem test_ok (a : Fin s × Bool) (t : ℕ) :
    fragment (regNum s t) (Tape.branch t a) = test a t := by
  have E : regNum s t (.inr (idx t 0)) = s+t := by
    change s+(idx t 0).val = _
    simp [idx,min_eq_left (show t ≤ 2*t by omega)]
  simp only [Tape.branch,test,fragment]
  split <;> simp only [fragment,E] <;> rfl

theorem value_ok (M : Machine s) (a : Fin s × Bool) (t : ℕ) (j : Reg s t) :
    fragment (regNum s t) (Tape.action M t a j) = valueAt M a t (regNum s t j) := by
  cases j with
  | inl i =>
    change _ = valueAt M a t i.val
    simp [Tape.action,fragment,valueAt,i.isLt,Fin.ext_iff]
  | inr i =>
    change _ = valueAt M a t (s+i.val)
    let d := M.move a.1 a.2
    have H : atPos t i + d = 0 ↔ i.val+d.toNat = t+(-d).toNat := by unfold atPos; omega
    have E : regNum s t (.inr (idx t (atPos t i + d))) =
        s+min (i.val+d.toNat-(-d).toNat) (2*t) := by
      change s+min (t+(atPos t i+d)).toNat (2*t) = _
      have e : (t+(atPos t i+d)).toNat = i.val+d.toNat-(-d).toNat := by unfold atPos; omega
      rw [e]
    simp only [Tape.action,valueAt,if_neg (show ¬s+i.val < s by omega),Nat.add_sub_cancel_left]
    by_cases h : atPos t i + d = 0
    · rw [if_pos h,if_pos (H.mp h)];rfl
    · rw [if_neg h,if_neg (mt H.mpr h)]
      exact congrArg Fragment.var E

theorem updates_ok (M : Machine s) (t : ℕ) (j : Reg s t) (as : List (Fin s × Bool)) :
    fragment (regNum s t) (Witness.Tree.all (fun a =>
      .inv (.both (Tape.branch t a) (.inv (Tape.action M t a j)))) as) =
      updates M t (regNum s t j) as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [Witness.Tree.all,fragment,test_ok,value_ok,updates,ih]

theorem next_ok (M : Machine s) (t : ℕ) (i : Fin (s+(2*t+1))) :
    fragment (regNum s t) (Tape.nextBit M t ((register s t).symm i)) =
      updates M t i.val (casesList s) := by
  obtain ⟨j,rfl⟩ := (register s t).surjective i
  rw [Equiv.symm_apply_apply]
  exact updates_ok ..

variable {A : Type} [Size A] [Wire A] {t i : A → ℕ}

theorem fast_test (a : Fin s × Bool) (ht : Fast t) :
    FormFast (fun x => test a (t x)) := by
  have H := FormFast.var ((const (lit s)).plus ht)
  apply (FormFast.var (const (lit a.1.val))).both
  by_cases e : a.2 = true
  · simpa only [e,if_true] using H
  · simpa only [e,if_false] using H.inv

theorem fast_value (M : Machine s) (a : Fin s × Bool) (ht : Fast t) (hi : Fast i) :
    FormFast (fun x => valueAt M a (t x) (i x)) := by
  let d := M.move a.1 a.2
  have S : Fast (fun _ : A => s) := const (lit s)
  have J := (hi.minus S).plus (const (lit d.toNat))
  have K : Fast (fun _ : A => (-d).toNat) := const (lit _)
  have R := S.plus (minimum (J.minus K) ((const (lit 2)).times ht))
  exact FormFast.ite (hi.lt S) (.bit (hi.eq (const (lit (M.next a.1 a.2).val))))
    (.ite (J.eq (ht.plus K)) (.bit (const (flag (M.write a.1 a.2)))) (.var R))

theorem fast_updates (M : Machine s) (as : List (Fin s × Bool)) (ht : Fast t) (hi : Fast i) :
    FormFast (fun x => updates M (t x) (i x) as) := by
  induction as with
  | nil => exact .bit (const (flag true))
  | cons a as ih => exact ((fast_test a ht).both (fast_value M a ht hi).inv).inv.both ih

theorem step (M : Machine s) {t : Bits → ℕ} (ht : Fast t) :
    Ready (fun x => Tape.stepPlan M (t x)) := by
  exact ready (s:=fun x => Tape.nextBit M (t x) ∘ (register s (t x)).symm)
    (w:=fun x => register s (t x)) (f:=fun x j => updates M (t x) j (casesList s))
    (count_reg s ht) (fast_updates M (casesList s) (first.trans ht) second)
    (fun x j => next_ok M (t x) j)

theorem fresh (M : Machine s) (t : ℕ) (i : Fin (s+(2*t+1))) :
    ((Tape.stepPlan M t).read i).val < (ops (Tape.stepPlan M t).circuit).length := by
  apply local_read (Tape.nextBit M t ∘ (register s t).symm) (register s t) _ i
  intro j
  simp only [Function.comp_apply,Tape.nextBit]
  cases casesList s <;> simp [Witness.Tree.all,Witness.Tree.size]

theorem generated (p : Tape.Program) : Access p := by
  let M := p.table.machine
  have T := evaluate p.ticks
  have W := evaluate p.width
  have H := timed (start M T W) (step M T) T (fun x => fresh M _)
  obtain ⟨r,hr,e⟩ := H.read
  refine ⟨H.gates,?_⟩
  apply ((same.pair (const (lit M.accept.val))).trans hr).cast
  intro x
  exact (e x (register p.states (p.ticks.eval x.length) (.inl M.accept))).symm

theorem writers (p q : Tape.Program) :
    Feed.Writes (Stream.Matrix.build p q) ∧ Feed.Writes (Paired.paired p q) :=
  write (generated p) (generated q)

#print axioms generated
#print axioms writers

end Study003.Stacks.Layout.Gate
