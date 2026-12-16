import FeedInput

/-! A reader to the left of the work row, in reflected block order.
Only fully consumed blocks are crossed as marks. A single blank between
the marks and the unread input is the cursor. -/
namespace Study003.Feed
open Blocks Sweep

structure Port (Q I : Type) where
  output : I
  start : Q
  stop : Q → Option Bool
  pull : Q → Bool
  select : Q → Bool → Column I → Q × (I → Edit I)

noncomputable section
open scoped Classical
set_option synthInstance.maxSize 4096
inductive Stage (Q I : Type) (k : ℕ) where
  | boot | pad | guard
  | enter : Q → Fin k → Stage Q I k
  | pass : Q → Fin k → Stage Q I k
  | seek : Q → Fin k → Stage Q I k
  | read : Q → Fin k → Stage Q I k
  | skip : Q → Fin k → Bool → Stage Q I k
  | home : Q → Fin k → Bool → Stage Q I k
  | give : Q → Fin k → Bool → Stage Q I k
  | go : Q → Fin k → (I → Edit I) → Option (Column I) → Stage Q I k
  | turn : Q → Fin k → (I → Edit I) → Column I → Stage Q I k
  | halt : Bool → Stage Q I k
  deriving Fintype

end

variable {Q I : Type} {k : ℕ} (p : Port Q I)
    (e : Alphabet (Cell (Column I)) k) (hk : 0 < k)

def empty (I : Type) : Column I := fun _ => none

def apply (d : I → Edit I) (a : Option (Column I)) (x y : Column I) : Column I :=
  fun i => localEdit a x y (d i)

def act : Stage Q I k → Letter k → Stage Q I k × Letter k × Dir
  | .boot,a => (.pad,a,.right)
  | .pad,a => (.guard,a,.right)
  | .guard,a => (.enter p.start ⟨0,hk⟩,a,.right)
  | .enter q j,a =>
    match p.stop q with
    | some b => (.halt b,a,.stay)
    | none => if p.pull q then (.pass q j,a,.left) else (.give q j false,a,.stay)
  | .pass q j,a => (.seek q j,a,.left)
  | .seek q j,a =>
    if a ⟨0,hk⟩ then (.seek q j,a,.left)
    else (.read q j,if j.val+1 < k then zero else mark,.left)
  | .read q j,a =>
    if h : j.val+1 < k then (.skip q ⟨j.val+1,h⟩ (a j),a,.right)
    else (.home q ⟨0,hk⟩ (a j),zero,.right)
  | .skip q j b,a => (.home q j b,a,.right)
  | .home q j b,a =>
    if a ⟨0,hk⟩ then (.home q j b,a,.right) else (.give q j b,a,.right)
  | .give q j b,a =>
    let x := match e.get a with | .data x => x | _ => empty I
    let r := p.select q b x
    (.go r.1 j r.2 none,a,.stay)
  | .go q j d t,a =>
    match e.get a with
    | .data x => (.go q j d (some x),e.put (.saved t x),.right)
    | _ => (.turn q j d (empty I),e.put (.data (apply d t (empty I) (empty I))),.left)
  | .turn q j d y,a =>
    match e.get a with
    | .saved t x => (.turn q j d x,e.put (.data (apply d t x y)),.left)
    | _ => (.enter q j,a,.right)
  | .halt b,a => (.halt b,a,.stay)

def unit : Device (Stage Q I k) k := ⟨.boot,.halt true,act p e hk⟩

def gap (d : ℕ) (u : List (Letter k)) := List.replicate d mark ++ u
def strip (d : ℕ) (u : List (Letter k)) := zero :: gap d (zero::u)

theorem gap_succ (d : ℕ) (u : List (Letter k)) : gap (d+1) u = mark :: gap d u := by
  simp [gap,List.replicate_succ]

theorem gap_tail (d : ℕ) (u : List (Letter k)) : gap d (mark::u) = gap (d+1) u := by
  simp [gap,List.replicate_succ',List.append_assoc]

def face (q : Q) (l r : List (Letter k)) :=
  spot q l.tail (l.headD zero :: r)

theorem face_cons (q : Q) (a : Letter k) (l r : List (Letter k)) :
    face q (a::l) r = spot q l (a::r) := rfl

theorem toward (m : Device Q k) (l r : List (Letter k)) {q q' : Q} {a b : Letter k}
    (ne : l ≠ []) (h : m.act q a = (q',b,.left)) :
    step m (spot q l (a::r)) = face q' l (b::r) := by
  cases l with
  | nil => contradiction
  | cons u l => exact Feed.left m u l r h

theorem seek (q : Q) (j : Fin k) (d : ℕ) (u v : List (Letter k)) :
    (step (unit p e hk))^[d] (face (.seek q j) (gap d (zero::u)) v) =
      spot (.seek q j) u (zero :: gap d v) := by
  induction d generalizing v with
  | zero => rfl
  | succ d ih =>
    rw [gap_succ,face_cons,Function.iterate_succ_apply]
    have ne : gap d (zero::u) ≠ [] := by simp [gap]
    rw [toward _ _ _ (q':=.seek q j) (b:=mark) ne rfl,ih,gap_tail]

theorem home (q : Q) (j : Fin k) (b : Bool) (d : ℕ) (u v : List (Letter k)) :
    (step (unit p e hk))^[d+1] (spot (.home q j b) u (gap d (zero::v))) =
      spot (.give q j b) (zero :: gap d u) v := by
  induction d generalizing u with
  | zero => exact Feed.right _ u v (a:=zero) rfl
  | succ d ih =>
    rw [gap_succ,Function.iterate_succ_apply]
    rw [Feed.right _ _ _ (q':=.home q j b) (b:=mark) rfl,ih,gap_tail]

end Study003.Feed
