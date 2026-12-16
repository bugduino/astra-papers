import LayoutOffset
import PairTransfer

/-! Read a single row and position without an oracle for flattened
positions. Only comparisons of the resulting names are needed. -/
namespace Study003.Stacks.Layout
open Fast Graph Stream Tape
variable {A : Type} [Size A] [Wire A] {V : A → Type} [∀ a, DecidableEq (V a)]
  {rs : ∀ a, Rows (V a)} {x y : ∀ a, V a}

abbrev Place := ℕ × ℕ
def addr {T : Type} (s : Rows T) (k : ℕ) : Place := (rowFor s k,colFor s k)
def value {T : Type} (s : Rows T) (d : T) (j : Place) :=
  ((s[j.1]?.getD [])[j.2]?).getD d

theorem value_flat {T : Type} (s : Rows T) (d : T) (k : Fin s.flatten.length) :
    value s d (addr s k.val) = s.flatten.get k := by
  obtain ⟨i,j,h,e,f⟩ := coordinates s k
  simp only [value,addr,h,e,f,List.getElem?_eq_getElem i.isLt,Option.getD_some]
  change ((s.get i)[j.val]?).getD d = _
  rw [List.getElem?_eq_getElem j.isLt]
  rfl

structure ByRow (rs : ∀ a, Rows (V a)) (x y : ∀ a, V a) : Prop where
  rows : Fast (fun a => (rs a).length)
  width : Fast (fun z : A × ℕ => spanAt (rs z.1) z.2)
  equal : Fast (fun z : (A × Place) × Place =>
    decide (value (rs z.1.1) (x z.1.1) z.1.2 = value (rs z.1.1) (x z.1.1) z.2))
  fst : Fast (fun z : A × Place => decide (value (rs z.1) (x z.1) z.2 = x z.1))
  snd : Fast (fun z : A × Place => decide (value (rs z.1) (x z.1) z.2 = y z.1))

def tokensOf (hs : ∀ a, Graph.Short (rs a)) (h : ByRow rs x y) : Tokens rs x y := by
  have P := starts hs h.width
  have R := row_fast h.rows P
  have J : Fast (fun z : A × ℕ => addr (rs z.1) z.2) :=
    R.pair (second.minus ((first.pair R).trans P))
  have L : Fast (fun a => (rs a).flatten.length) := by
    apply ((same.pair h.rows).trans P).cast
    intro a
    simp [startAt]
  refine {
    row := fun a => rowFor (rs a)
    eq := fun a i j => decide (value (rs a) (x a) (addr (rs a) i) =
      value (rs a) (x a) (addr (rs a) j))
    l := fun a i => decide (value (rs a) (x a) (addr (rs a) i) = x a)
    r := fun a i => decide (value (rs a) (x a) (addr (rs a) i) = y a)
    rows := h.rows
    count := L
    whichRow := R
    equal := ?_
    fst := (first.pair J).trans h.fst
    snd := (first.pair J).trans h.snd
    member := fun a => row_mem (rs a)
    compare := fun a i j => by rw [value_flat,value_flat]
    left := fun a i => by rw [value_flat]
    right := fun a i => by rw [value_flat] }
  have a : Fast (fun z : (A × ℕ) × ℕ => z.1.1) := first.trans first
  exact ((a.pair (first.trans J)).pair ((a.pair second).trans J)).trans h.equal

abbrev AccessRows (p q : Program) :=
  ByRow (V:=fun i => Emit.Name (Fin (Dense.instanceOf p q i).size))
    (fun i => (Dense.instanceOf p q i).output.rows)
    (fun i => (Dense.instanceOf p q i).output.first)
    (fun i => (Dense.instanceOf p q i).output.second)

def rawOf {p q : Program} (h : AccessRows p q) : Raw p q :=
  tokensOf (fun i => (Matrix.short_of (Dense.instance_correct p q i).2.2).1) h

theorem write_both {p q : Program} (h : AccessRows p q) :
    Feed.Writes (Matrix.build p q) ∧ Feed.Writes (Paired.paired p q) :=
  ⟨final_tokens (rawOf h),Paired.write_pair (rawOf h)⟩

#print axioms write_both

end Study003.Stacks.Layout
