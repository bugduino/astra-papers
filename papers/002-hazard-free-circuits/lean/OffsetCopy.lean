import OffsetWork

/-! Address arithmetic for parity, source-copy passes and previously
allocated handles. A reused handle produces no new instruction. -/
namespace Hazard.Build.Costed.Alloc
open Direct Emit Recolor
variable {I : Type}

def dual (f : Bool → Writer I ℕ) :=
  thenDo (f false) fun x => thenDo (f true) fun y => done (x,y)

theorem dual_ok {f : Bool → Writer I ℕ} {g : Bool → Gen I}
    (h : ∀ a, Spec (f a) (g a)) : Spec (dual f) (runPair g) :=
  (h false).seq fun x => (h true).seq fun y => done_ok (x,y)

def parityStep (i : I) (a : Ids) (b : Bool) :=
  bothSides true (bothSides false (literal i true) (done (sel a (!b))))
    (bothSides false (literal i false) (done (sel a b)))

theorem parityStep_ok (i : I) (a : Ids) (b : Bool) :
    Spec (parityStep i a b) (bitStep i a b) :=
  combine_ok _ (combine_ok _ (literal_ok i true) (done_ok _))
    (combine_ok _ (literal_ok i false) (done_ok _))

def parities : List I → Writer I Ids
  | [] => dual (fun a => put (.con (!a)))
  | i :: l => thenDo (parities l) (fun z => dual (parityStep i z))

theorem parities_ok (l : List I) : Spec (parities l) (pairParity l) := by
  induction l with
  | nil => exact dual_ok (fun b => put_ok (.con (!b)))
  | cons i l ih => exact ih.seq fun z => dual_ok (parityStep_ok i z)

def xorList (l : List I) (a : Bool) := thenDo (parities l) (fun z => done (sel z a))

theorem xor_ok (l : List I) (a : Bool) : Spec (xorList l a) (Direct.parity l a) :=
  (parities_ok l).seq fun z => done_ok (sel z a)

def old (l : List Ids) (i : ℕ) (a : Bool) : Writer I ℕ :=
  match (Flat.seek l i).1 with
  | none => put (.con (need a false))
  | some z => done (sel z a)

theorem old_ok (l : List Ids) (i : ℕ) (a : Bool) :
    Spec (I:=I) (old l i a) (takeId l i a) := by
  rw [old,takeId,(Flat.seek_eq l i).1]
  cases l[i]? with
  | none => exact put_ok (.con (need a false))
  | some z => exact done_ok (sel z a)

variable {f : I → Bool → Writer I ℕ} {g : I → Bool → Gen I}

def oneLine (f : I → Bool → Writer I ℕ) (l : List Ids) (a : Bool) : Op I → Writer I ℕ
  | .con b => put (.con (need a b))
  | .inp i => f i a
  | .neg p => old l p (!a)
  | .gate b p q => bothSides (need a b) (old l p a) (old l q a)

theorem oneLine_ok (h : ∀ i a, Spec (f i a) (g i a)) (l : List Ids) (a : Bool) (op : Op I) :
    Spec (oneLine f l a op) (setUp g l a op) := by
  cases op with
  | con b => exact put_ok _
  | inp i => exact h i a
  | neg p => exact old_ok _ _ _
  | gate b p q => exact combine_ok _ (old_ok _ _ _) (old_ok _ _ _)

def copyRows (f : I → Bool → Writer I ℕ) : Mem I → Writer I (List Ids)
  | [] => done []
  | op :: src => thenDo (copyRows f src) fun v =>
      thenDo (dual (fun a => oneLine f v a op)) (fun w => done (w :: v))

theorem copyRows_ok (h : ∀ i a, Spec (f i a) (g i a)) (src : Mem I) :
    Spec (copyRows f src) (populate g src) := by
  induction src with
  | nil => exact done_ok []
  | cons op src ih =>
    exact ih.seq fun v =>
      (dual_ok (fun a => oneLine_ok h v a op)).seq fun w => done_ok (w :: v)

def copyNet (src : Mem I) (f : I → Bool → Writer I ℕ) :=
  thenDo (copyRows f src) (fun l => old l 0 true)

theorem copyNet_ok (src : Mem I) (h : ∀ i a, Spec (f i a) (g i a)) :
    Spec (copyNet src f) (replicateNet src g) :=
  (copyRows_ok h src).seq fun l => old_ok l 0 true

end Hazard.Build.Costed.Alloc
