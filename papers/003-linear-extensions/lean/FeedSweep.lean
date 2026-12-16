import FeedRead

/-! The sweep edits all registers without touching the read cursor.
The extra column on the far end also handles a completely empty row. -/
namespace Study003.Feed
open Blocks Sweep
variable {Q I : Type} {k : ℕ} (p : Port Q I)
    (e : Alphabet (Cell (Column I)) k) (hk : 0 < k) (z : e.blank = .boundary)

def core (b : Bool) : Processor Q I where
  initial := p.start
  accept := p.start
  select q := p.select q b

def line (v : List (Column I)) := v.map fun x => e.put (.data x)

variable (q : Q) (j : Fin k)

include z in
theorem travel (b : Bool) (d : I → Edit I) (t : Option (Column I))
    (u : Letter k) (l : List (Letter k)) (v : List (Column I)) :
    let m := (core p b).sweep
    (step (unit p e hk))^[2*v.length+1]
      (spot (.go q j d t) (u::l) (line e v)) =
    spot (.turn q j d (m.first v)) l (u::line e (m.row d t v)) := by
  dsimp only
  induction v generalizing u l t with
  | nil =>
    have H : (unit p e hk).act (.go q j d t) zero =
        (.turn q j d (empty I),e.put (.data (apply d t (empty I) (empty I))),.left) := by
      have g : e.get zero = .boundary := by rw [show zero = e.put e.blank from e.zero.symm,e.read,z]
      simp only [unit,act,g]
    change step (unit p e hk) (spot _ _ []) = _
    rw [extend]
    exact Feed.left _ _ _ [] H
  | cons a v ih =>
    have H : (unit p e hk).act (.go q j d t) (e.put (.data a)) =
        (.go q j d (some a),e.put (.saved t a),.right) := by simp only [unit,act,e.read]
    let y := (core p b).sweep.first v
    have R : (unit p e hk).act (.turn q j d y) (e.put (.saved t a)) =
        (.turn q j d a,e.put (.data (apply d t a y)),.left) := by simp only [unit,act,e.read]
    rw [List.length_cons,show 2*(v.length+1)+1 = (2*v.length+1+1)+1 by omega,
      Function.iterate_succ_apply,Function.iterate_succ_apply']
    change step _ ((step _)^[2*v.length+1] (step _ (spot _ _ (e.put (.data a)::line e v)))) = _
    rw [Feed.right _ _ _ H,ih]
    exact Feed.left _ _ _ _ R

include z in
theorem launch (b : Bool) (l : List (Letter k)) (v : List (Column I)) :
    let r := p.select q b ((core p b).sweep.first v)
    step (unit p e hk) (spot (.give q j b) l (line e v)) =
      spot (.go r.1 j r.2 none) l (line e v) := by
  dsimp only
  cases v with
  | nil =>
    have g : e.get zero = .boundary := by rw [show zero = e.put e.blank from e.zero.symm,e.read,z]
    simp only [line,List.map_nil]
    rw [extend,extend (.go _ _ _ _ : Stage Q I k)]
    apply Feed.stay
    simp only [unit,act,g]
    rfl
  | cons a v =>
    simp only [line,List.map_cons]
    apply Feed.stay
    simp only [unit,act,e.read]
    rfl

include z in
theorem sweep (b : Bool) (l : List (Letter k)) (v : List (Column I)) :
    let r := (core p b).sweep.next (q,v)
    (step (unit p e hk))^[2*v.length+3] (spot (.give q j b) (zero::l) (line e v)) =
      spot (.enter r.1 j) (zero::l) (line e r.2) := by
  dsimp only
  have g : e.get zero = .boundary := by rw [show zero = e.put e.blank from e.zero.symm,e.read,z]
  rw [show 2*v.length+3 = (2*v.length+1+1)+1 by omega,
    Function.iterate_succ_apply,Function.iterate_succ_apply',launch _ _ _ z,
    travel p e hk z _ _ b]
  apply Feed.right
  simp only [unit,act,g,Local.next,core,Processor.sweep]

include z in
theorem advance (b : Bool) (l : List (Letter k)) (x : Stacks I) (h : ℕ) (fits : Fits x h) :
    let r := (core p b).tick (q,x)
    (step (unit p e hk))^[2*h+3]
      (spot (.give q j b) (zero::l) (line e (cells x 0 h))) =
    spot (.enter r.1 j) (zero::l) (line e (cells r.2 0 (h+1))) := by
  have H := sweep p e hk z q j b l (cells x 0 h)
  have eq := Processor.one (core p b) (q,x) h fits
  unfold Processor.table at eq
  dsimp only at H eq
  rw [cells_length,eq] at H
  exact H

end Study003.Feed
