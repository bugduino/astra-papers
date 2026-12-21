import Halves
import MarksClock
namespace PriceTime.Quad
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

abbrev Vertex (n : ℕ) := Cube (Walk.bits n)
abbrev Task (n : ℕ) := Vertex n × Keys
abbrev Head := State × Keys
def ports (x : Head) : Twice × Twice := gearbox (tiny (x.1,x.2.1)).1
def finish (x : Head × (Twice × Twice)) : Head :=
  let t := tiny (gearbox.symm x.2,x.1.2.2)
  (t.1,(tiny (x.1.1,x.1.2.1)).2,t.2)
def part (n : ℕ) (u : Task (n+1)) := Walk.halve n u.1
def head (n : ℕ) (u : Task (n+1)) : Head := ((part n u).2,u.2)
def a (n : ℕ) (u : Task (n+1)) : Task n := ((part n u).1.1,(ports (head n u)).1.1)
def b (n : ℕ) (u : Task (n+1)) : Task n :=
  ((Walk.fast n (a n u)).1,(ports (head n u)).1.2)
def c (n : ℕ) (u : Task (n+1)) : Task n := ((part n u).1.2,(ports (head n u)).2.1)
def d (n : ℕ) (u : Task (n+1)) : Task n :=
  ((Walk.fast n (c n u)).1,(ports (head n u)).2.2)
def join (n : ℕ) (u : Task (n+1)) (v w x y : Task n) : Task (n+1) :=
  let h := finish (head n u,((v.2,w.2),(x.2,y.2)))
  ((Walk.halve n).symm ((w.1,y.1),h.1),h.2)

lemma rotated (n : ℕ) (u : Task (n+1)) :
    Walk.fast (n+1) u = join n u (Walk.fast n (a n u)) (Walk.fast n (b n u))
      (Walk.fast n (c n u)) (Walk.fast n (d n u)) := by rw [Walk.fast]; rfl

def plan : Plan Task where
  key _ := Radix.key _
  bound i := Radix.size (Task i)
  le _ x := (Radix.code x).isLt.le
  act n := Walk.fast n
  zero _ := rfl
  a := a
  b := b
  c := c
  d := d

abbrev Input := NodeIn Task
def level (u : Input) := u.1
def chunk (u : Input) := u.2
def lower (u : Input) := Walk.halve u.1 u.2.1
def top (u : Input) := head u.1 u.2
def A (u : Input) := Walk.fast u.1 (a u.1 u.2)
def B (u : Input) := Walk.fast u.1 (b u.1 u.2)
def C (u : Input) := Walk.fast u.1 (c u.1 u.2)
def D (u : Input) := Walk.fast u.1 (d u.1 u.2)

lemma smallDim : Small plan.outer (fun z => Walk.bits (level z)) := by
  apply ((Small.num 184).mul (Small.size plan.outer)).mono
  intro z; rw [bitsValue]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
lemma upperDim : Small plan.outer (fun z => Walk.bits (level z + 1)) := by
  simp only [Walk.bits]; exact (smallDim.add smallDim).add (.num 184)
lemma sizeNode (n : ℕ) : Radix.size (Task n) = 2^(Walk.bits n + 46) := by
  rw [prodSize,cubeSize,pow_add]
  exact congrArg (2^Walk.bits n * ·) (show Radix.size Keys = 2^46 by decide)
lemma taskWidth (n) (x : Task n) : width (Radix.key _ x) ≤ Walk.bits n + 46 + 1 :=
  width_le ((Radix.code x).isLt.le.trans (sizeNode _).le)

lemma sourceWidth : Small plan.outer (fun z => width (plan.input z)) :=
  ((upperDim.add (.num 46)).add (.num 1)).mono fun z => taskWidth _ z.2
lemma childWidth (f : ∀ i, Task (i+1) → Task i) :
    Small plan.outer (fun z => width (plan.ans f z)) :=
  ((smallDim.add (.num 46)).add (.num 1)).mono fun z => taskWidth _ (Walk.fast _ (f _ z.2))

lemma sizeHalf : Fast plan.outer (fun z => Radix.size (Vertex z.1)) := by
  have n : Fast plan.outer level := Fast.arg 0 (fun _ => rfl) plan.indexSmall.widths
  have h := (Fast.num 2).power n plan.indexSmall
  have w : Fast plan.outer (fun z => Walk.bits (level z)) :=
    ((Fast.num 184).mul (h.sub (.num 1))).congr fun z => (bitsValue _).symm
  exact cubeLen w smallDim
#print axioms rotated
#print axioms sizeHalf
end
end PriceTime.Quad
