import GateTree

/-! Composition rules for formulas at variable offsets. -/
namespace Study003.Stacks.Layout.Gate
open Fast
variable {A B : Type} [Size A] [Wire A] [Size B] [Wire B] {p q : A → Fragment}

structure FormFast (f : A → Fragment) : Prop where
  width : Fast (fun x => (f x).width)
  root : MapFast (fun x => (f x).root)
  items : Codes (fun z : A × ℕ => (f z.1).items z.2)

namespace FormFast

omit [Wire A] [Wire B] in
theorem pull {g : B → A} (h : FormFast p) (e : Fast g) :
    FormFast (fun x => p (g x)) :=
  ⟨e.trans h.width,(e.par same).trans h.root,h.items.pull (e.par same)⟩

omit [Wire A] in
theorem cast (h : FormFast p) (e : ∀ a, p a = q a) : FormFast q := funext e ▸ h

theorem single {f : A → Code} (h : Fast f) : Codes (fun a => [f a]) :=
  Series.cons (f:=f) h (Series.nil initCode)

theorem var {i : A → ℕ} (h : Fast i) : FormFast (fun x => Fragment.var (i x)) :=
  ⟨const zero,(first.trans h).plus second,Series.nil initCode⟩

theorem bit {b : A → Bool} (h : Fast b) : FormFast (fun x => Fragment.bit (b x)) :=
  ⟨const (lit 1),const zero,
    single ((const zero).pair ((first.trans h).pair ((const zero).pair (const zero))))⟩

theorem inv (h : FormFast p) : FormFast (fun x => (p x).inv) :=
  ⟨h.width.trans inc,const zero,h.items.append
    (single ((const (lit 1)).pair ((const (flag false)).pair (h.root.pair (const zero)))))⟩

theorem both (h : FormFast p) (g : FormFast q) : FormFast (fun x => (p x).both (q x)) := by
  have K : Fast (fun z : A × ℕ => (z.1,z.2+(p z.1).width)) :=
    first.pair (second.plus (first.trans h.width))
  have L := h.root.plus (first.trans g.width)
  have R := K.trans g.root
  exact ⟨(h.width.plus g.width).trans inc,const zero,h.items.append
    ((g.items.pull K).append (single ((const (lit 2)).pair ((const (flag false)).pair
      (L.pair R)))))⟩

theorem cond {b : A → Bool} (k : Fast b) (h : FormFast p) (g : FormFast q) :
    FormFast (fun x => if b x then p x else q x) := by
  refine ⟨(k.cond h.width g.width).cast ?_,((first.trans k).cond h.root g.root).cast ?_,
    (Series.cond (first.trans k) h.items g.items).cast ?_⟩
  all_goals intro x; dsimp only; split <;> rfl

end FormFast

end Study003.Stacks.Layout.Gate
