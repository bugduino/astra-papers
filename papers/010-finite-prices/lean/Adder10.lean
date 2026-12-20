import Gates10
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}
variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}
open Cert
variable {w : ℕ} {a b : X → ℤ}

def args (w : ℕ) (a b : X → ℤ) (c : X → Bool) (x : X) :=
  Sum.elim (digits w a x) (Sum.elim (digits w b x) (fun _ : Unit => c x))

def adc : (w : ℕ) → (a b : X → ℤ) → (c : X → Bool) →
    Num (args w a b c) w (fun x => a x + b x + valBit (c x)) (40*w)
  | 0, a, b, c =>
    (Block.select (Fin.elim0 : Fin 0 → _) (args 0 a b c)).same (fun _ => rfl)
      (fun _ => funext (fun i => Fin.elim0 i))
  | w+1,a,b,c => by
    let x := args (w+1) a b c
    let bot := fun op => triple x (.inl 0) (.inr (.inl 0)) (.inr (.inr ())) op
    let run := ((bot lowSum).join (bot carry)).keep
    let digit := fun (op : Bool → Bool → Bool → Bool) y => op (oddBit (a y)) (oddBit (b y)) (c y)
    let f' (y) := Sum.elim (x y)
      (Sum.elim (fun _ : Unit => digit lowSum y) (fun _ : Unit => digit carry y))
    let hi := adc w (fun y => a y/2) (fun y => b y/2) (digit carry)
    let src : Fin w ⊕ Fin w ⊕ Unit → (Fin (w+1) ⊕ Fin (w+1) ⊕ Unit) ⊕ Unit ⊕ Unit :=
      Sum.elim (fun i => .inl (.inl i.succ))
        (Sum.elim (fun i => .inl (.inr (.inl i.succ))) (fun _ => .inr (.inr ())))
    have eq (y) : f' y ∘ src =
        args w (fun y => a y/2) (fun y => b y/2) (digit carry) y := by
      funext i; rcases i with i|i|i <;> rfl
    let step := run.next (hi.inputs f' src eq).keep
    let select : Fin (w+1) → ((Fin (w+1) ⊕ Fin (w+1) ⊕ Unit) ⊕ Unit ⊕ Unit) ⊕ Fin w :=
      Fin.cases (.inl (.inr (.inl ()))) Sum.inr
    refine ((step.post select).weaken (by omega : 20+20+40*w ≤ 40*(w+1))).same (fun _ => rfl) ?_
    intro y
    funext j
    cases j using Fin.cases with
    | zero => exact (carry_split _ _ _).1.symm
    | succ i =>
      change digitAt i.val (a y/2+b y/2+valBit (digit carry y)) =
        digitAt i.val ((a y+b y+valBit (c y))/2)
      rw [(carry_split _ _ _).2]

def add (w : ℕ) (a b : X → ℤ) :
    Num (fun x => Sum.elim (digits w a x) (digits w b x)) w (fun x => a x + b x) (1+40*w) := by
  let f (x) := Sum.elim (digits w a x) (digits w b x)
  let src : Fin w ⊕ Fin w ⊕ Unit → (Fin w ⊕ Fin w) ⊕ Unit :=
    Sum.elim (fun i => .inl (.inl i)) (Sum.elim (fun i => .inl (.inr i)) Sum.inr)
  let step := (adc w a b (fun _ => false)).inputs (fun x => Sum.elim (f x) (fun _ => false))
    src (by intro x; funext j; rcases j with j|j|j <;> rfl)
  refine ((constant f false).keep.next step).same (fun _ => rfl) ?_
  intro x; simp [digits,valBit]

def addAt (f : X → BitVec I) (w : ℕ) (a b : X → ℤ) (u v : Fin w → I)
    (hu : ∀ x, f x ∘ u = digits w a x) (hv : ∀ x, f x ∘ v = digits w b x) :
    Num f w (fun x => a x+b x) (1+40*w) :=
  (add w a b).inputs f (Sum.elim u v) (by
    intro x; funext j
    cases j with
    | inl i => exact congrFun (hu x) i
    | inr i => exact congrFun (hv x) i)

def together (v : Num f w a n) (u : Num f w b m) :
    Num f w (fun x => a x+b x) (n+m+(1+40*w)) :=
  (v.join u).next (add w a b)

#print axioms add
end
end Astra.Build
