import StackWires

/-!
Unary index operations. Multiplication adds a saved unary operand once
per symbol of the other one. Access to bit i pops up to i cells and
returns false on an empty stack. No random access operation is used.
-/
namespace Study003.Stacks
open Tape
namespace Fast

theorem addition : Fast (fun x : ℕ × ℕ => x.1+x.2) := by
  apply (inc.simpleCount 1 (by simp)).cast
  rintro ⟨n,m⟩
  change (fun j => j+1)^[n] m = n+m
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,Nat.succ_add]

theorem subtract : Fast (fun x : ℕ × ℕ => x.1-x.2) := by
  apply (swap.trans (dec.simpleCount 0 (by intro n; simp))).cast
  rintro ⟨n,m⟩
  change (fun j => j-1)^[m] n = n-m
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply',ih,Nat.sub_sub]

theorem multiply : Fast (fun x : ℕ × ℕ => x.1*x.2) := by
  let f := fun t : ℕ × ℕ => (t.1,t.1+t.2)
  have st : Fast f := first.pair addition
  have formula (n x y : ℕ) : f^[n] (x,y) = (x,n*x+y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Nat.succ_mul]
      simp [f,add_comm,add_assoc,add_left_comm]
  have loop := st.count (Poly.id.add (Poly.id.mul .id)) (by
    rintro n ⟨x,y⟩
    rw [formula]
    simp only [szP,szN]
    have := Nat.mul_le_mul (show n ≤ n+(x+y) by omega) (show x ≤ n+(x+y) by omega)
    omega)
  apply ((same.par (supply zero)).trans (loop.trans second)).cast
  rintro ⟨x,y⟩
  exact congrArg Prod.snd (formula x y 0)

theorem index : Fast (fun x : Bits × ℕ => x.1[x.2]?.getD false) := by
  apply (swap.trans ((pop.simpleCount 0 (by intro x; simp)).trans head)).cast
  rintro ⟨xs,n⟩
  change ((List.tail (α:=Bool))^[n] xs).head?.getD false = xs[n]?.getD false
  induction n generalizing xs with
  | zero => cases xs <;> simp
  | succ n ih => rw [Function.iterate_succ_apply,ih]; simp

theorem len : Fast (fun x : Bits => x.length) := by
  have z := simpleScan (fun n _ => n+1) (fun _ => inc) 1 (by simp)
  have h (bs : Bits) (m : ℕ) : bs.foldl (fun n _ => n+1) m = bs.length+m := by
    induction bs generalizing m with
    | nil => simp
    | cons b bs ih =>
      rw [List.foldl_cons,ih,List.length_cons]
      omega
  exact ((supply zero).trans z).cast (fun xs => h xs 0)

variable {A : Type} [Size A] [Wire A]
variable {f g : A → ℕ} {u v : A → Bool}

theorem plus (h : Fast f) (j : Fast g) : Fast (fun x => f x + g x) :=
  (h.pair j).trans addition
theorem minus (h : Fast f) (j : Fast g) : Fast (fun x => f x - g x) :=
  (h.pair j).trans subtract
theorem times (h : Fast f) (j : Fast g) : Fast (fun x => f x * g x) :=
  (h.pair j).trans multiply
theorem le (h : Fast f) (j : Fast g) : Fast (fun x => decide (f x ≤ g x)) :=
  ((h.minus j).trans empty).cast fun x => by simp [Nat.sub_eq_zero_iff_le]
theorem flip (h : Fast u) : Fast (fun x => !u x) :=
  (h.cond (const (flag false)) (const (flag true))).cast fun x => by cases u x <;> rfl
theorem lt (h : Fast f) (j : Fast g) : Fast (fun x => decide (f x < g x)) :=
  (j.le h).flip.cast fun x => by apply Bool.eq_iff_iff.mpr; simp
theorem both (h : Fast u) (j : Fast v) : Fast (fun x => u x && v x) :=
  (h.cond j (const (flag false))).cast fun x => by cases u x <;> rfl
theorem either (h : Fast u) (j : Fast v) : Fast (fun x => u x || v x) :=
  (h.cond (const (flag true)) j).cast fun x => by cases u x <;> rfl
theorem sameBit (h : Fast u) (j : Fast v) : Fast (fun x => u x == v x) :=
  (h.cond j j.flip).cast fun x => by cases u x <;> cases v x <;> rfl
theorem eq (h : Fast f) (j : Fast g) : Fast (fun x => decide (f x = g x)) :=
  ((h.le j).both (j.le h)).cast fun x => by
    apply Bool.eq_iff_iff.mpr
    simp [le_antisymm_iff]

#print axioms multiply
#print axioms index

end Fast
end Study003.Stacks
