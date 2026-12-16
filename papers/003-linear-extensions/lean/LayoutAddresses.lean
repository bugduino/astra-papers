import LayoutRows

/-! A name has two tag bits, an index and an entry bit. The same
four fields encode input variables, path positions, auxiliary pairs
and cutoffs. Comparisons are compiled on these fields. -/
namespace Study003.Stacks.Layout
open Fast Graph Stream Tape
abbrev Address := (Bool × Bool × ℕ) × Bool

def code {n : ℕ} (x : Emit.Name (Fin n)) : Address :=
  (Emit.Stream.Bits.address x.1,x.2)

theorem code_inj {n : ℕ} : Function.Injective (code (n:=n)) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ e
  cases a <;> cases x <;> simp [code,Emit.Stream.Bits.address,Fin.ext_iff] at e ⊢ <;> exact e

def compareName (a b : Address) :=
  ((a.1.1 == b.1.1) && (a.1.2.1 == b.1.2.1)) &&
    (decide (a.1.2.2 = b.1.2.2) && (a.2 == b.2))

theorem compare_ok {n : ℕ} (x y : Emit.Name (Fin n)) :
    compareName (code x) (code y) = decide (x=y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← code_inj.eq_iff]
  simp [compareName,Prod.ext_iff,and_assoc]

variable {A : Type} [Size A] [Wire A]

theorem compare_fast {f g : A → Address} (h : Fast f) (j : Fast g) :
    Fast (fun x => compareName (f x) (g x)) := by
  have a := h.trans first
  have b := j.trans first
  have k := a.trans second
  have l := b.trans second
  exact (((a.trans first).sameBit (b.trans first)).both
    ((k.trans first).sameBit (l.trans first))).both
      (((k.trans second).eq (l.trans second)).both ((h.trans second).sameBit (j.trans second)))

variable {n : A → ℕ} {o : ∀ a, Emit.Output (Fin (n a))}

structure Addresses (o : ∀ a, Emit.Output (Fin (n a))) : Prop where
  rows : Fast (fun a => (o a).rows.length)
  width : Fast (fun z : A × ℕ => spanAt (o z.1).rows z.2)
  cell : Fast (fun z : A × Place => code (value (o z.1).rows (o z.1).first z.2))
  left : Fast (fun a => code (o a).first)
  right : Fast (fun a => code (o a).second)

theorem addresses (h : Addresses o) :
    ByRow (fun a => (o a).rows) (fun a => (o a).first) (fun a => (o a).second) := by
  refine ⟨h.rows,h.width,?_,?_,?_⟩
  · have a : Fast (fun z : (A × Place) × Place => z.1.1) := first.trans first
    exact (compare_fast (first.trans h.cell) ((a.pair second).trans h.cell)).cast
      fun _ => compare_ok _ _
  · exact (compare_fast h.cell (first.trans h.left)).cast fun _ => compare_ok _ _
  · exact (compare_fast h.cell (first.trans h.right)).cast fun _ => compare_ok _ _

abbrev Directory (p q : Program) :=
  Addresses (n:=fun i => (Dense.instanceOf p q i).size)
    (fun i => (Dense.instanceOf p q i).output)

theorem write_addresses {p q : Program} (h : Directory p q) :
    Feed.Writes (Matrix.build p q) ∧ Feed.Writes (Paired.paired p q) :=
  write_both (p:=p) (q:=q) (addresses h)

#print axioms write_addresses

end Study003.Stacks.Layout
