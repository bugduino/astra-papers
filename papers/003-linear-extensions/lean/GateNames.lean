import LayoutNormalize

/-! A wire is either an original input, a slot of one particular
gate, or a slack variable. The two sides have disjoint namespaces.
Slot zero of every gate stores its output. -/
namespace Study003.Stacks.Layout.Gate
open Gates Compiler
variable {n m k l : ℕ}

abbrev Key := ℕ × ℕ × ℕ × ℕ

def slot : (g : Gates.Op n) → Local g → ℕ
  | .const _, _ | .neg _, _ => 0
  | .conj _ _, i => (i : Fin 6).val

theorem slot_zero (g : Gates.Op n) : slot g (out g) = 0 := by cases g <;> rfl

theorem slot_inj (g : Gates.Op n) : Function.Injective (slot g) := by
  cases g with
  | const _ | neg _ => intro i j _; exact Subsingleton.elim (α:=Unit) i j
  | conj _ _ => exact fun _ _ e => Fin.ext e

def extra : {n m : ℕ} → (p : Circuit n m) → ℕ → Extra p → ℕ × ℕ
  | _,_,.done,_,x => Empty.elim x
  | _,_,.step g p,b,x => Sum.elim (fun i => (b,slot g i)) (extra p (b+1)) x

theorem lower (p : Circuit n m) (b : ℕ) (u : Extra p) : b ≤ (extra p b u).1 := by
  induction p generalizing b with
  | done => exact Empty.elim u
  | step g p ih =>
    change Local g ⊕ Extra p at u
    cases u with
    | inl => exact le_rfl
    | inr i => exact (Nat.le_succ b).trans (ih (b+1) i)

theorem extra_inj (p : Circuit n m) (b : ℕ) : Function.Injective (extra p b) := by
  induction p generalizing b with
  | done => exact fun u => Empty.elim u
  | step g p ih =>
    intro i j e
    change Local g ⊕ Extra p at i j
    cases i <;> cases j
    · exact congrArg Sum.inl (slot_inj g (congrArg Prod.snd e))
    · rename_i _ y
      exact False.elim ((Nat.not_succ_le_self b) ((lower p (b+1) y).trans (le_of_eq (congrArg Prod.fst e).symm)))
    · rename_i x _
      exact False.elim ((Nat.not_succ_le_self b) ((lower p (b+1) x).trans (le_of_eq (congrArg Prod.fst e))))
    · exact congrArg Sum.inr (ih (b+1) e)

def sideCode (p : Circuit n m) : Side p → ℕ × ℕ × ℕ
  | .inl i => (0,i.val,0)
  | .inr (.inl g) => (1,extra p 0 g)
  | .inr (.inr none) => (2,0,0)
  | .inr (.inr (some i)) => (2,i.val+1,0)

theorem side_inj (p : Circuit n m) : Function.Injective (sideCode p) := by
  rintro (a|a|_|a) (b|b|_|b) <;> simp [sideCode,(extra_inj p 0).eq_iff,Fin.val_inj]
  intro H
  exact Nat.succ_ne_zero _ (congrArg Prod.fst H.symm)

def control : Key := (0,0,0,0)

def name (p : Circuit n m) (q : Circuit k l) : Vars p q → Key
  | none => control
  | some (.inl i) => (1,sideCode p i)
  | some (.inr i) => (2,sideCode q i)

theorem name_inj (p : Circuit n m) (q : Circuit k l) :
    Function.Injective (name p q) := by
  rintro (_|a|a) (_|b|b) <;> simp [name,control,(side_inj p).eq_iff,(side_inj q).eq_iff] <;>
    intro H <;> exact Nat.succ_ne_zero _ (congrArg Prod.fst H.symm)

def pin (z b j : ℕ) : Key :=
  if b ≤ j then (z,0,j-b,0) else (z,1,b-1-j,0)

theorem advance {V : Type} (f : V → Key) (z b : ℕ) (v : V) (w : Fin n → V)
    (hv : f v = (z,1,b,0)) (hw : ∀ i, f (w i) = pin z b i.val) :
    ∀ i, f (cons v w i) = pin z (b+1) i.val := by
  rintro ⟨_|i,h⟩
  · simp [cons,pin,hv]
  · simp [cons,hw,pin,Nat.succ_sub_succ_eq_sub]
    split <;> simp [show b-(i+1) = b-1-i by omega]

end Study003.Stacks.Layout.Gate
