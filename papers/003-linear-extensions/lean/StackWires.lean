import StackOps

/-!
Copying and discarding a tape use its actual length. In particular
duplicating an input for two sequential subroutines has a cost.
-/
namespace Study003.Stacks
open Tape
variable {A B C D : Type} [Size A] [Size B] [Size C] [Size D]
namespace Fast

theorem basic (o : Op A B) (compiled : Compiled o) (f : A → B) (e : ∀ x, (o.run x).1 = f x)
    (t : ∀ x, (o.run x).2 ≤ size x+1) (s : ∀ x, size (f x) ≤ size x+1) : Fast f :=
  ⟨o,_,Poly.id.add (.const 1),compiled,fun x => ⟨e x,t x,s x⟩⟩

theorem init : Fast (fun x : A => (x,())) :=
  basic .init Compiled.init _ (fun _ => rfl) (fun _ => Nat.succ_pos _) (by simp)

theorem done : Fast (fun x : A × Unit => x.1) :=
  basic .done Compiled.done _ (fun _ => rfl) (fun _ => Nat.succ_pos _) (by rintro ⟨_,_⟩; simp)

theorem swap : Fast (fun x : A × B => (x.2,x.1)) :=
  basic .swap Compiled.swap _ (fun _ => rfl) (fun _ => Nat.succ_pos _) (by rintro ⟨_,_⟩; simp [add_comm])

theorem zip : Fast (fun x : (A × B) × (C × D) => ((x.1.1,x.2.1),(x.1.2,x.2.2))) :=
  basic .zip Compiled.zip _ (fun _ => rfl) (fun _ => Nat.succ_pos _) (by
    rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; simp only [szP]; omega)

theorem flag (b : Bool) : Fast (fun _ : Unit => b) :=
  basic (.flag b) (Compiled.flag b) _ (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)

theorem zero : Fast (fun _ : Unit => (0:ℕ)) :=
  basic .zero Compiled.zero _ (fun _ => rfl) (fun _ => le_rfl) (fun _ => by simp)

theorem inc : Fast (fun n : ℕ => n+1) :=
  basic .inc Compiled.inc _ (fun _ => rfl) (fun _ => Nat.succ_pos _) (fun _ => le_rfl)

theorem dec : Fast (fun n : ℕ => n-1) :=
  basic .dec Compiled.dec _ (fun _ => rfl) (fun _ => Nat.succ_pos _) (by intro n; simp; omega)

theorem empty : Fast (fun n : ℕ => decide (n=0)) :=
  basic .empty Compiled.empty _ (fun _ => rfl) (fun _ => le_rfl) (fun _ => Nat.succ_pos _)

theorem nil : Fast (fun _ : Unit => ([] : Bits)) :=
  basic .nil Compiled.nil _ (fun _ => rfl) (fun _ => le_rfl) (by simp)

theorem push (b : Bool) : Fast (fun x : Bits => b::x) :=
  basic (.push b) (Compiled.push b) _ (fun _ => rfl) (fun _ => Nat.succ_pos _) (by simp)

theorem pop : Fast (fun x : Bits => x.tail) :=
  basic .pop Compiled.pop _ (fun _ => rfl) (fun _ => Nat.succ_pos _) (by intro x; simp; omega)

theorem head : Fast (fun x : Bits => x.head?.getD false) :=
  basic .head Compiled.head _ (fun _ => rfl) (fun _ => le_rfl) (fun _ => Nat.succ_pos _)

theorem supply {c : B} (h : Fast (fun _ : Unit => c)) : Fast (fun x : A => (x,c)) :=
  init.trans (same.par h)

theorem simpleScan (f : A → Bool → A) (h : ∀ b, Fast (fun x => f x b))
    (k : ℕ) (g : ∀ x b, size (f x b) ≤ size x + k) :
    Fast (fun t : Bits × A => t.1.foldl f t.2) := by
  apply scan f h (Poly.id.add (Poly.id.mul (.const k)))
  intro bs x
  have H (s : Bits) (a : A) : size (s.foldl f a) ≤ size a + s.length*k := by
    induction s generalizing a with
    | nil => simp
    | cons b s ih =>
      rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
      have := g a b
      exact (ih (f a b)).trans (by omega)
  exact (H bs x).trans (Nat.add_le_add (Nat.le_add_left _ _)
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

theorem simpleCount {f : A → A} (h : Fast f)
    (k : ℕ) (g : ∀ x, size (f x) ≤ size x + k) :
    Fast (fun t : ℕ × A => f^[t.1] t.2) := by
  apply h.count (Poly.id.add (Poly.id.mul (.const k)))
  intro n x
  have H (j : ℕ) : size (f^[j] x) ≤ size x + j*k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      exact (g _).trans (by omega)
  exact (H n).trans (Nat.add_le_add (Nat.le_add_left _ _)
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

theorem rev : Fast (fun x : Bits => x.reverse) := by
  have h := simpleScan (fun xs b => b::xs) push 1 (by simp)
  apply ((supply nil).trans h).cast
  intro xs
  have H (s t : Bits) : s.foldl (fun u b => b::u) t = s.reverse ++ t := by
    induction s generalizing t with
    | nil => simp
    | cons b s ih => simp [ih]
  exact (H xs []).trans (List.append_nil _)

end Fast

class Wire (A : Type) [Size A] : Prop where
  copy : Fast (fun x : A => (x,x))
  erase : Fast (fun _ : A => ())

open Fast
instance : Wire Unit where
  copy := init
  erase := same
instance : Wire Bool where
  copy := basic .dup Compiled.dup _ (fun _ => rfl) (fun _ => by simp [Op.run]) (fun _ => le_rfl)
  erase := basic .forget Compiled.forget _ (fun _ => rfl) (fun _ => Nat.succ_pos _) (by simp)
instance [Wire A] [Wire B] : Wire (A × B) where
  copy := (Wire.copy.par Wire.copy).trans zip
  erase := (Wire.erase.par Wire.erase).trans done

instance : Wire ℕ where
  copy := by
    have z : Fast (fun _ : Unit => ((0:ℕ),(0:ℕ))) := (init.trans (zero.par zero))
    have step := (inc.par inc).simpleCount 2 (by rintro ⟨x,y⟩; simp only [szP,szN]; omega)
    apply ((supply z).trans step).cast
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]
  erase := empty.trans (Wire.erase (A:=Bool))

instance : Wire Bits where
  copy := by
    have z : Fast (fun _ : Unit => (([]:Bits),([]:Bits))) := init.trans (nil.par nil)
    let f := fun t : Bits × Bits => fun b => (b::t.1,b::t.2)
    have step := simpleScan f (fun b => (push b).par (push b)) 2
      (by rintro ⟨x,y⟩ b; simp only [f,szP,szL,List.length_cons]; omega)
    have H (s t : Bits) : s.foldl f (t,t) = (s.reverse ++ t,s.reverse ++ t) := by
      induction s generalizing t with
      | nil => simp
      | cons b s ih =>
        rw [List.foldl_cons]
        exact (ih (b::t)).trans (by simp)
    exact (rev.trans ((supply z).trans step)).cast fun xs =>
      (H xs.reverse []).trans (by simp)
  erase := head.trans (Wire.erase (A:=Bool))

namespace Fast
variable {f : A → B} {g : A → C}

theorem first [Wire B] : Fast (fun t : A × B => t.1) :=
  (same.par Wire.erase).trans done
theorem second [Wire A] : Fast (fun t : A × B => t.2) :=
  swap.trans first

theorem pair [Wire A] (a : Fast f) (b : Fast g) : Fast (fun x => (f x,g x)) :=
  Wire.copy.trans (a.par b)

theorem const [Wire A] {b : B} (h : Fast (fun _ : Unit => b)) : Fast (fun _ : A => b) :=
  Wire.erase.trans h

theorem lit (n : ℕ) : Fast (fun _ : Unit => n) := by
  induction n with
  | zero => exact zero
  | succ n ih => exact ih.trans inc

theorem cond [Wire A] {p : A → Bool} {u : A → B} (a : Fast p) (b : Fast f) (c : Fast u) :
    Fast (fun x => if p x then f x else u x) :=
  (a.pair same).trans (b.branch c)

end Fast

#print axioms Fast.pair
#print axioms Fast.cond

end Study003.Stacks
