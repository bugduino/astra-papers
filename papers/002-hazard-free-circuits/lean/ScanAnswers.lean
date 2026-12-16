import ScanTests

/-! Eager evaluation of a successful answer. Every output coordinate
is evaluated once, even if the caller never asks for it. -/
namespace Hazard.Build.Costed.Rates
open BinaryField.Scan Resolver Fast Recolor Public
variable {K D J I : Type} {b c : ℕ} [Field K] [DecidableEq D]
   (r : Engine K J)

def material (dims : List D) (nodes : Slot b → K) (pts : Slot b → D → K)
    (u : Bool ⊕ Option (K × J)) : Job (Bool ⊕ Choice D K J) :=
  match u with
  | .inl v => ⟨.inl v,1⟩
  | .inr none => ⟨.inl false,1⟩
  | .inr (some (t,j)) =>
    let l := fill dims (fun i => r.read (Expr.curve nodes pts t i))
    ⟨.inr (fun i => (look 0 i l.out).out,j),l.cost+1⟩

def paint (xs : I → List (List D)) (z : Choice D K J × I) :=
  probe r z.1.2 (Expr.name (xs z.2) (fun d => Expr.val (z.1.1 d)))

def ask [DecidableEq K] (p : Data I K J D b) (xs : I → List (List D))
    (q : Ask I D K J b) :=
  let ⟨old,i,o,⟨x,y⟩,a,d⟩ := q
  let pts := points old.1 x y
  let m := fun t => Expr.name (xs i) (Expr.curve p.nodes pts t)
  let s := run r old.2 o p.nodes m (fun v => if v then a else d) (p.fieldList ×ˢ p.mapList)
  let z := material r p.dims p.nodes pts s.out
  Job.mk z.out (s.cost+z.cost)

def materialTime (b c : ℕ) := loop (b+1) (Expr.curveTime b*c+1)+1
def askTime (b c : ℕ) := actionTime b*c + materialTime b c

variable [Evaluator K] {maps : J → K → Color} {r}

omit [Evaluator K] in
theorem curve_limit (b : ℕ) : Expr.curveTime b ≤ actionTime b := by
  have H := Nat.le_mul_of_pos_left (Expr.curveTime b) (Nat.succ_pos b)
  exact H.trans ((Nat.le_add_left _ _).trans (Nat.le_succ _))

theorem material_spec (ok : Correct r maps c) (dims : List D) (full : ∀ i, i ∈ dims)
    (len : dims.length ≤ b+1) (nodes : Slot b → K) (pts : Slot b → D → K)
    (u : Bool ⊕ Option (K × J)) :
    (material r dims nodes pts u).out = (match u with
      | .inl v => .inl v
      | .inr none => .inl false
      | .inr (some (t,j)) => .inr (vector nodes pts t,j)) ∧
    (material r dims nodes pts u).cost ≤ materialTime b c := by
  rcases u with v|(_|⟨t,j⟩)
  · exact ⟨rfl,Nat.succ_pos _⟩
  · exact ⟨rfl,Nat.succ_pos _⟩
  · let f := fun i => r.read (Expr.curve nodes pts t i)
    have h (i) : (f i).cost ≤ Expr.curveTime b*c :=
      (ok.read _).2.trans (Nat.mul_le_mul_right _ (Expr.curve_le _ _ _ _))
    have eq : (fun i => (look 0 i (fill dims f).out).out) = vector nodes pts t :=
      funext fun i => (fill_eq dims f 0 i (full i)).trans (ok.read _).1
    exact ⟨congrArg (fun z => Sum.inr (z,j)) eq,
      Nat.add_le_add_right ((fill_spec dims f _ h).2.trans (loop_le len le_rfl)) 1⟩

variable [DecidableEq K] [Fintype K] [Fintype D] [Fintype J]

theorem paint_ok (p : Data I K J D b) (h : Adequate p) (ok : Correct r p.maps c)
    (xs : I → List (List D)) (hx : ∀ i, Spells b (p.name i) (xs i))
    (z : Choice D K J × I) :
    (paint r xs z).out = (menu p).color z.1 z.2 ∧
      (paint r xs z).cost ≤ paintTime b*c := by
  obtain ⟨eq,hc⟩ := paint_spec p h xs hx z
  exact ⟨(probe_le ok _ _).1.trans eq,(probe_le ok _ _).2.trans (Nat.mul_le_mul_right _ hc)⟩

theorem ask_ok (p : Data I K J D b) (h : Adequate p) (ok : Correct r p.maps c)
    (xs : I → List (List D)) (hx : ∀ i, Spells b (p.name i) (xs i))
    (q : Ask I D K J b) :
    (ask r p xs q).out = answer (menu p) q ∧ (ask r p xs q).cost ≤ askTime b c := by
  rcases q with ⟨old,i,o,⟨x,y⟩,a,d⟩
  let pts := points old.1 x y
  let m := fun t => Expr.name (xs i) (Expr.curve p.nodes pts t)
  let msg := fun v : Bool => if v then a else d
  let order := p.fieldList ×ˢ p.mapList
  let w := search p.maps old.2 o p.nodes m msg order
  obtain ⟨eq,hc⟩ := run_le ok old.2 o p.nodes m msg order
  obtain ⟨out,lim⟩ := action_spec p h i _ (hx i) old o x y a d
  have bound : w.cost + Fintype.card D * Expr.curveTime b+1 ≤ actionTime b := lim
  obtain ⟨same,fee⟩ := material_spec ok p.dims h.allDims
    (h.nd.length_le_card.trans h.dimsBound) p.nodes pts w.out
  have hw : w.cost ≤ actionTime b := (Nat.le_add_right _ _).trans ((Nat.le_succ _).trans bound)
  unfold w m msg pts order at *
  simp only [ask,eq]
  exact ⟨same.trans out,Nat.add_le_add (hc.trans (Nat.mul_le_mul_right _ hw)) fee⟩

end Hazard.Build.Costed.Rates
