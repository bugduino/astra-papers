import Switched
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [AddCommGroup A]

namespace LetterChange
def blocked (a b t : A) (p : Equiv.Perm A) := decide (p b + t = p a)

def change (a b t : A) (p : Equiv.Perm A) : Equiv.Perm A :=
  if blocked a b t p then p else p.trans (Equiv.swap (p b) (p b + t))

def undo (b t : A) (flag : Bool) (p : Equiv.Perm A) : Equiv.Perm A :=
  if flag then p else p.trans (Equiv.swap (p b - t) (p b))

theorem first (a b t : A) (p : Equiv.Perm A) (h : a = b → t = 0) :
    change a b t p a = p a := by
  unfold change
  split
  · rfl
  · rename_i hn
    simp only [blocked,decide_eq_true_eq] at hn
    apply Equiv.swap_apply_of_ne_of_ne _ (Ne.symm hn)
    exact fun e => hn (by rw [h (p.injective e),add_zero,e])

theorem second (a b t : A) (p : Equiv.Perm A) :
    (if blocked a b t p then change a b t p a else change a b t p b) = p b + t := by
  unfold change
  split
  · rename_i h
    exact (of_decide_eq_true h).symm
  · exact Equiv.swap_apply_left _ _

theorem restore (a b t : A) (p : Equiv.Perm A) :
    undo b t (blocked a b t p) (change a b t p) = p := by
  unfold change undo
  split
  · rfl
  · ext i
    simp only [Equiv.trans_apply,Equiv.swap_apply_left,add_sub_cancel_right,
      Equiv.swap_apply_self]

def alter (x y u : R → A) (π : Scramble R A) : Scramble R A :=
  fun i => change (x i) (y i) (u i) (π i)

def flags (x y u : R → A) (π : Scramble R A) : R → Bool :=
  fun i => blocked (x i) (y i) (u i) (π i)

def readBack (x y : R → A) (π : Scramble R A) (f : R → Bool) :=
  fun i => if f i then π i (x i) else π i (y i)

def original (y u : R → A) (π : Scramble R A) (f : R → Bool) : Scramble R A :=
  fun i => undo (y i) (u i) (f i) (π i)

theorem first_word (x y u : R → A) (π : Scramble R A) (h : ∀ i, x i = y i → u i = 0) :
    twist (alter x y u π) x = twist π x := funext fun i => first _ _ _ _ (h i)

theorem second_word (x y u : R → A) (π : Scramble R A) :
    readBack x y (alter x y u π) (flags x y u π) = twist π y + u :=
  funext fun _ => second _ _ _ _

theorem original_word (x y u : R → A) (π : Scramble R A) :
    original y u (alter x y u π) (flags x y u π) = π :=
  funext fun _ => restore _ _ _ _

end LetterChange
end Candidate
