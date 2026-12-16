import LayoutTemplates

/-! Compile each ticket and its two contributions to the output. -/
namespace Study003.Stacks.Layout
open Fast Graph Emit Link
variable {A : Type} [Size A] [Wire A] {n : A → ℕ} {d : A → Address}
  {j a p : A → ℕ} {i : ∀ x, Fin (n x)} {u v w : ∀ x, Atom (Fin (n x))}

theorem paths (h : Fast p) :
    PairFast (n:=n) (fun x => track (p x)) := fun b =>
  ((const (flag true)).pair ((const (flag false)).pair h)).pair (const (flag b))

theorem auxes (h : Fast a) :
    PairFast (n:=n) (fun x => slot (.aux (a x))) := fun b =>
  ((const (flag false)).pair ((const (flag true)).pair h)).pair (const (flag b))

theorem vars (h : Fast (fun x => (i x).val)) :
    PairFast (fun x => input (i x)) := fun b =>
  ((const (flag false)).pair ((const (flag false)).pair h)).pair (const (flag b))

theorem cuts (h : Fast j) (b : Bool) :
    Fast (fun x => code (n:=n x) (.cut (j x),b)) :=
  ((const (flag true)).pair ((const (flag true)).pair h)).pair (const (flag b))

theorem entryLinks (hd : Fast d) (hp : Fast p) (hj : Fast j)
    (hi : Fast (fun x => (i x).val)) :
    Sheet (fun x => rename ((Ticket.entry (j x) (i x)).linkRows (p x))) d := by
  have P := paths (n:=n) hp
  have Q := paths (n:=n) (hp.trans inc)
  have R := paths (n:=n) ((hp.trans inc).trans inc)
  exact appendRows (left_link hd P Q (vars hi) (cuts hj false))
    (right_link hd Q R (vars hi) (cuts hj true))

theorem clauseLinks (hd : Fast d) (hp : Fast p) (hj : Fast j)
    (ha : Fast a) (l : ∀ x, Emit.Row (Fin (n x))) :
    Sheet (fun x => rename ((Ticket.clause (j x) (a x) (l x)).linkRows (p x))) d := by
  have P := paths (n:=n) hp
  have Q := paths (n:=n) (hp.trans inc)
  have R := paths (n:=n) ((hp.trans inc).trans inc)
  have S := paths (n:=n) (((hp.trans inc).trans inc).trans inc)
  have H := auxes (n:=n) ha
  exact appendRows (appendRows (left_link hd P Q H (cuts hj false))
    (right_link hd Q R H (cuts hj true))) (direct_link hd R S H)

structure AtomFast (u : ∀ x, Atom (Fin (n x))) : Prop where
  name : Fast (fun x => (u x).var.val)
  sign : Fast (fun x => (u x).positive)

theorem AtomFast.neg (h : AtomFast u) : AtomFast (fun x => (u x).neg) :=
  ⟨h.name,h.sign.flip⟩

def literals {ι : Type} (j a : ℕ) (xs : List (Atom ι)) : Rows (Name ι) :=
  xs.flatMap fun x => sixRows (slot (.aux a)) (input x.var) x.positive (.cut j,false) (.cut j,true)

theorem litCons (hd : Fast d) (hj : Fast j) (ha : Fast a) (hu : AtomFast u)
    {xs : ∀ x, List (Atom (Fin (n x)))}
    (h : Sheet (fun x => rename (literals (j x) (a x) (xs x))) d) :
    Sheet (fun x => rename (literals (j x) (a x) (u x :: xs x))) d :=
  appendRows (six hd (auxes ha) (vars hu.name) hu.sign (cuts hj false) (cuts hj true)) h

open Emit.Stream (Phase chunk)

def runPart {ι : Type} (b : Phase) : ℕ → List (Ticket ι) → Rows (Name ι)
  | _,[] => []
  | k,t :: ts => chunk b k t ++ runPart b (k+t.steps) ts

structure TicketFast (t : ∀ x, Ticket (Fin (n x))) : Prop where
  steps : Fast (fun x => (t x).steps)
  rows : ∀ {p : A → ℕ} {d : A → Address}, Fast d → Fast p → ∀ b : Phase,
    Sheet (fun x => rename (chunk b (p x) (t x))) d

theorem entry (hj : Fast j) (hi : Fast (fun x => (i x).val)) :
    TicketFast (fun x => Ticket.entry (j x) (i x)) := by
  refine ⟨const (lit 2),?_⟩
  intro p d hd hp b
  cases b
  · exact entryLinks hd hp hj hi
  · exact Sheet.nil hd

theorem clause (hj : Fast j) (ha : Fast a) {l : ∀ x, Emit.Row (Fin (n x))}
    (h : ∀ {d : A → Address}, Fast d →
      Sheet (fun x => rename (literals (j x) (a x) (l x).atoms)) d) :
    TicketFast (fun x => Ticket.clause (j x) (a x) (l x)) := by
  refine ⟨const (lit 3),?_⟩
  intro p d hd hp b
  cases b
  · exact clauseLinks hd hp hj ha l
  · exact h hd

theorem one (hj : Fast j) (ha : Fast a) (hu : AtomFast u) :
    TicketFast (fun x => Ticket.clause (j x) (a x) (.one (u x))) :=
  clause hj ha fun hd => litCons hd hj ha hu (xs:=fun _ => []) (Sheet.nil hd)

theorem two (hj : Fast j) (ha : Fast a) (hu : AtomFast u) (hv : AtomFast v) :
    TicketFast (fun x => Ticket.clause (j x) (a x) (.two (u x) (v x))) :=
  clause hj ha fun hd =>
    litCons hd hj ha hu (litCons hd hj ha hv (xs:=fun _ => []) (Sheet.nil hd))

theorem three (hj : Fast j) (ha : Fast a) (hu : AtomFast u) (hv : AtomFast v)
    (hw : AtomFast w) :
    TicketFast (fun x => Ticket.clause (j x) (a x) (.three (u x) (v x) (w x))) :=
  clause hj ha fun hd =>
    litCons hd hj ha hu (litCons hd hj ha hv (litCons hd hj ha hw (xs:=fun _ => []) (Sheet.nil hd)))

def BlockFast (ts : ∀ x, List (Ticket (Fin (n x)))) :=
  ∀ {p : A → ℕ} {d : A → Address}, Fast d → Fast p → ∀ b : Phase,
    Sheet (fun x => rename (runPart b (p x) (ts x))) d

theorem BlockFast.nil : BlockFast (n:=n) (fun _ => []) :=
  fun hd _ _ => Sheet.nil hd

theorem TicketFast.cons {t : ∀ x, Ticket (Fin (n x))} {ts : ∀ x, List (Ticket (Fin (n x)))}
    (h : TicketFast t) (k : BlockFast ts) : BlockFast (fun x => t x :: ts x) :=
  fun hd hp b => appendRows (h.rows hd hp b) (k hd (hp.plus h.steps) b)

end Study003.Stacks.Layout
