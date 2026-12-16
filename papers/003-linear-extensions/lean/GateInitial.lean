import GateRegisters

/-! Initial symbols on the actual source tape. The instance is part
of the input to the writer. The witness remains a set of projections. -/
namespace Study003.Stacks.Layout.Gate
open Fast
open Tape (Machine register load atPos)
variable {s : ℕ}

def initCell (x : Bits) (w t i : ℕ) : Fragment :=
  let p := i-t
  let j := p-(x.length+1)
  let k := j-x.length
  if i < t then .bit false
  else if p ≤ x.length then .bit (decide (p < x.length))
  else if j < x.length then .bit (x[j]?.getD false)
  else if k < w then .var k else .bit false

def initial (M : Machine s) (x : Bits) (w t i : ℕ) : Fragment :=
  if i < s then .bit (decide (i = M.start.val)) else initCell x w t (i-s)

theorem initial_ok (M : Machine s) (x : Bits) (w t : ℕ) (i : Fin (s+(2*t+1))) :
    fragment (fun j : Fin w => j.val)
      (Tape.first M t (load x w) ((register s t).symm i)) = initial M x w t i.val := by
  obtain ⟨j,rfl⟩ := (register s t).surjective i
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change fragment _ (.const (decide (j = M.start))) = initial M x w t j.val
    simp [initial,j.isLt,fragment,Fin.ext_iff]
  | inr j =>
    change _ = initial M x w t (s+j.val)
    rw [initial,if_neg (by omega),Nat.add_sub_cancel_left]
    have neg : atPos t j < 0 ↔ j.val < t := by unfold atPos; omega
    have idx : (atPos t j).toNat = j.val-t := by unfold atPos; omega
    simp only [Tape.first,load,neg,idx,initCell]
    by_cases h : j.val < t
    · rw [if_pos h,if_pos h];rfl
    rw [if_neg h,if_neg h]
    by_cases p : j.val-t ≤ x.length
    · rw [if_pos p,if_pos p];rfl
    rw [if_neg p,if_neg p]
    by_cases q : j.val-t-(x.length+1) < x.length
    · rw [dif_pos q,if_pos q,List.getElem?_eq_getElem q];rfl
    rw [dif_neg q,if_neg q]
    by_cases r : j.val-t-(x.length+1)-x.length < w
    · rw [dif_pos r,if_pos r];rfl
    · rw [dif_neg r,if_neg r];rfl

variable {A : Type} [Size A] [Wire A] {u v : A → Fragment}

theorem FormFast.ite {P : A → Prop} [DecidablePred P]
    (k : Fast (fun x => decide (P x))) (h : FormFast u) (g : FormFast v) :
    FormFast (fun x => if P x then u x else v x) :=
  (FormFast.cond k h g).cast fun _ => by simp

theorem fast_cell {x : A → Bits} {w t i : A → ℕ}
    (hx : Fast x) (hw : Fast w) (ht : Fast t) (hi : Fast i) :
    FormFast (fun a => initCell (x a) (w a) (t a) (i a)) := by
  have n := hx.trans len
  have p := hi.minus ht
  have j := p.minus (n.trans inc)
  have k := j.minus n
  have z : FormFast (fun _ : A => Fragment.bit false) := .bit (const (flag false))
  exact FormFast.ite (hi.lt ht) z
    (.ite (p.le n) (.bit (p.lt n))
    (.ite (j.lt n) (.bit ((hx.pair j).trans index))
    (.ite (k.lt hw) (.var k) z)))

theorem fast_initial (M : Machine s) {t w : Bits → ℕ} (ht : Fast t) (hw : Fast w) :
    Registers (fun x => initial M x (w x) (t x)) := by
  have i : Fast (fun z : Bits × ℕ => z.2) := second
  exact FormFast.ite (i.lt (const (lit s))) (.bit (i.eq (const (lit M.start.val))))
    (fast_cell first (first.trans hw) (first.trans ht) (i.minus (const (lit s))))

theorem count_reg (s : ℕ) {t : Bits → ℕ} (ht : Fast t) :
    Fast (fun x => s+(2*t x+1)) :=
  (const (lit s)).plus (((const (lit 2)).times ht).trans inc)

theorem start (M : Machine s) {t w : Bits → ℕ} (ht : Fast t) (hw : Fast w) :
    Ready (fun x => Tape.initPlan M (t x) (load x (w x))) := by
  exact ready (s:=fun x => Tape.first M (t x) (load x (w x)) ∘ (register s (t x)).symm)
    (w:=fun _ => id) (count_reg s ht) (fast_initial M ht hw) (fun x i => initial_ok M x _ _ i)

#print axioms start

end Study003.Stacks.Layout.Gate
