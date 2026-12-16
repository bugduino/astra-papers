import KeyClock

/-! Look up signed templates and previously created gate numbers by
successively removing one list cell and decrementing the offset.
Misses stop at the end of the list, even for an invalid offset. -/
namespace Hazard.Build.Direct.Flat
open Emit Recolor Fast Public

variable {T I : Type} {n : ℕ}

def seek : List T → ℕ → Option T × ℕ
  | [],_ => (none,1)
  | a::_,0 => (some a,1)
  | _::l,i+1 => let z := seek l i; (z.1,z.2+1)

theorem seek_eq (l : List T) (i : ℕ) :
    (seek l i).1 = l[i]? ∧ (seek l i).2 ≤ l.length+1 := by
  induction l generalizing i with
  | nil => simp [seek]
  | cons a l ih =>
    cases i with
    | zero => simp [seek]
    | succ i =>
      simp only [seek,List.getElem?_cons_succ,List.length_cons]
      exact ⟨(ih i).1,Nat.succ_le_succ (ih i).2⟩

def recall (l : List Ids) (i : ℕ) (v : Bool) : Bill I :=
  let z := seek l i
  (match z.1 with
   | none => constant (need v false)
   | some a => use (sel a v), z.2)

theorem recall_eq (l : List Ids) (i : ℕ) (v : Bool) :
    (recall (I:=I) l i v).1 = takeId l i v := by
  simp only [recall,takeId,(seek_eq l i).1]
  cases l[i]? <;> rfl

abbrev Library (n : ℕ) := List (Bill (Fin n) × Bill (Fin n))

def template (a : Library n) (i : Fin n) (v : Bool) : Bill (Fin n) :=
  let t := seek a i.val
  let r := t.1.getD ((constant false,0),(constant false,0))
  (if v then r.2.1 else r.1.1,t.2)

theorem template_eq (f : Fin n → Bool → Bill (Fin n)) (i : Fin n) (v : Bool) :
    (template (bank f) i v).1 = (f i v).1 := by
  simp only [template,(seek_eq (bank f) i.val).1]
  cases v <;> simp [bank,List.getElem?_ofFn,i.isLt]

def line (a : Library n) (l : List Ids) (v : Bool) : Op (Fin n) → Bill (Fin n)
  | .con b => (constant (need v b),0)
  | .inp i => template a i v
  | .neg i => recall l i (!v)
  | .gate b i j =>
    let x := recall (I:=Fin n) l i v
    let y := recall (I:=Fin n) l j v
    (binary (need v b) x.1 y.1,x.2+y.2)

theorem line_eq (f : Fin n → Bool → Bill (Fin n)) (l : List Ids)
    (v : Bool) (op : Op (Fin n)) :
    (line (bank f) l v op).1 = setUp (fun i a => (f i a).1) l v op := by
  cases op <;> simp only [line,setUp,template_eq,recall_eq]

theorem line_le (f : Fin n → Bool → Bill (Fin n)) (l : List Ids)
    (v : Bool) (op : Op (Fin n)) :
    (line (bank f) l v op).2 ≤ n+1+2*(l.length+1) := by
  have cap (i : ℕ) : (seek (bank f) i).2 ≤ n+1 := by
    simpa [bank] using (seek_eq (bank f) i).2
  cases op with
  | con _ => exact Nat.zero_le _
  | inp i => exact (cap i.val).trans (Nat.le_add_right _ _)
  | neg i => exact (seek_eq l i).2.trans (by omega)
  | gate _ i j =>
    exact (Nat.add_le_add (seek_eq l i).2 (seek_eq l j).2).trans (by omega)

#guard seek [7,3,7] 2 == (some 7,3)
#guard seek [1,2] 9999 == (none,3)

end Hazard.Build.Direct.Flat
