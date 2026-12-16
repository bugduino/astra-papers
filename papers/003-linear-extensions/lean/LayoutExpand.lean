import LayoutTicket

/-! Row expansion on the compiled machine, including the negated
pairs in three-literal rows. Unused atom positions are ignored. -/
namespace Study003.Stacks.Layout
open Fast Graph Emit Link
variable {A : Type} [Size A] [Wire A] {n : A → ℕ} {d : A → Address}
  {j a p : A → ℕ} {u v w : ∀ x, Atom (Fin (n x))}

theorem expand_one (hj : Fast j) (ha : Fast a) (hu : AtomFast u) :
    BlockFast (fun x => (Emit.Row.one (u x)).expand (j x) (a x)) :=
  (entry hj hu.name).cons ((one hj ha hu).cons BlockFast.nil)

theorem expand_two (hj : Fast j) (ha : Fast a) (hu : AtomFast u) (hv : AtomFast v) :
    BlockFast (fun x => (Emit.Row.two (u x) (v x)).expand (j x) (a x)) :=
  (entry hj hu.name).cons ((entry hj hv.name).cons
    ((two hj ha hu hv).cons ((two hj (ha.trans inc) hu.neg hv.neg).cons BlockFast.nil)))

theorem expand_three (hj : Fast j) (ha : Fast a) (hu : AtomFast u)
    (hv : AtomFast v) (hw : AtomFast w) :
    BlockFast (fun x => (Emit.Row.three (u x) (v x) (w x)).expand (j x) (a x)) := by
  intro p d hd hp phase
  have b := ha.trans inc
  have c := b.trans inc
  have e := c.trans inc
  exact (entry hj hu.name).cons ((entry hj hv.name).cons ((entry hj hw.name).cons
    ((three hj ha hu hv hw).cons ((two hj b hu.neg hv.neg).cons
    ((two hj c hu.neg hw.neg).cons ((two hj e hv.neg hw.neg).cons BlockFast.nil)))))) hd hp phase

variable {r : ∀ x, Emit.Row (Fin (n x))}

structure RowFast (r : ∀ x, Emit.Row (Fin (n x))) : Prop where
  len : Fast (fun x => (r x).atoms.length)
  get : ∀ i : ℕ, AtomFast (fun x => ((r x).atoms[i]?).getD ((r x).atoms.head
    (by cases r x <;> simp [Emit.Row.atoms])))

def pick {ι : Type} (r : Emit.Row ι) (i : ℕ) :=
  (r.atoms[i]?).getD (r.atoms.head (by cases r <;> simp [Emit.Row.atoms]))

theorem RowFast.expand (h : RowFast r) (hj : Fast j) (ha : Fast a) :
    BlockFast (fun x => (r x).expand (j x) (a x)) := by
  intro p d hd hp b
  have u : AtomFast (fun x => pick (r x) 0) := h.get 0
  have v : AtomFast (fun x => pick (r x) 1) := h.get 1
  have w : AtomFast (fun x => pick (r x) 2) := h.get 2
  have Z := Sheet.cond (h.len.eq (const (lit 1))) (expand_one hj ha u hd hp b)
    (Sheet.cond (h.len.eq (const (lit 2))) (expand_two hj ha u v hd hp b)
      (expand_three hj ha u v w hd hp b))
  convert Z using 1
  funext x
  dsimp only
  cases r x <;> rfl

def delta {ι : Type} (r : Emit.Row ι) := ((r.expand 0 0).map Ticket.steps).sum

theorem delta_eq {ι : Type} (r : Emit.Row ι) (j a : ℕ) :
    ((r.expand j a).map Ticket.steps).sum = delta r := by cases r <;> rfl

theorem delta_bound {ι : Type} (r : Emit.Row ι) : delta r ≤ 18 := by
  cases r <;> simp [delta,Emit.Row.expand,Ticket.steps]

theorem RowFast.delta (h : RowFast r) : Fast (fun x => Layout.delta (r x)) := by
  apply ((h.len.eq (const (lit 1))).cond (const (lit 5))
    ((h.len.eq (const (lit 2))).cond (const (lit 10)) (const (lit 18)))).cast
  intro x
  cases r x <;> rfl

theorem RowFast.used (h : RowFast r) : Fast (fun x => (r x).used) := by
  apply ((h.len.eq (const (lit 1))).cond (const (lit 1))
    ((h.len.eq (const (lit 2))).cond (const (lit 2)) (const (lit 4)))).cast
  intro x
  cases r x <;> rfl

end Study003.Stacks.Layout
