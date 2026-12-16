import LinkWeights

/-! A normalized input row records its signed variable names only. -/
namespace Study003.Emit
open Study003.Link (Atom Block)

inductive Row (ι : Type) where
  | one (x : Atom ι)
  | two (x y : Atom ι)
  | three (x y z : Atom ι)

def erase {ι : Type} (b : Block ι) : Row ι :=
  match b.row with
  | .one _ x => .one x
  | .two _ _ x y => .two x y
  | .three _ _ _ _ x y z => .three x y z

end Study003.Emit
