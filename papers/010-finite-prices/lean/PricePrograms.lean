import IntegerDraw
import LocalProof
namespace Astra.Finite
noncomputable section
section
open Classical Finset
variable {J I P C D U' O Q E : Type} [Fintype I] [Fintype J] [Fintype P]
  [Fintype D] [Fintype U'] [Fintype O] [Fintype Q] [Fintype E]
  {T k t b a d e w H M l : ℕ}
variable {A : Data I P D H} {B : Data O Q E M} {F : Finset (V J)}

def coupledEval (c : Coupled A B F U') (r : D → I → ℕ) (s : E → O → ℕ)
    (x : Sample I D T d) (y : Sample O E T e) (j : J) : ℤ :=
  chargeInt c.aux (c.bits (A.report x.1.2) (B.report y.1.2)) (Coupled.mass J D E H M T d e) j +
  integerEval c.left x r 0 j + integerEval c.right y s 0 j

lemma coupledEval_eq (c : Coupled A B F U') (r : D → I → ℕ) (s : E → O → ℕ)
    (hr : RowsOf A r) (hs : RowsOf B s)
    (x : Sample I D T d) (y : Sample O E T e) (j : J) :
    (coupledEval c r s x y j:ℝ) = c.prices x y j := by
  have ha := integerEval_eq (A.blank c.left) x r 0 hr (fun j => by simp [Data.blank]) j
  have hb := integerEval_eq (B.blank c.right) y s 0 hs (fun j => by simp [Data.blank]) j
  change (integerEval c.left x r 0 j:ℝ) = raw A c.left x j at ha
  change (integerEval c.right y s 0 j:ℝ) = raw B c.right y j at hb
  unfold coupledEval
  rw [Int.cast_add,Int.cast_add,ha,hb]
  exact congrArg (fun w : ℝ => w + raw A c.left x j + raw B c.right y j)
    (chargeInt_eq c.aux (fun z => c.bits z (B.report y.1.2)) _ _ j)

end
set_option synthInstance.maxSize 8192
variable {i o N L budget : ℕ}

namespace Cubic
def matrix (s : Setup i) (x : X i) :=
  joinedInts (Fixed.relabeled s.order) (s.routes x.1)
    (byTap s.c s.f (a:=a i) (fun _ => id) x.2)
lemma matrix_ok (s : Setup i) (x : X i) : RowsOf (s.data x) (matrix s x) :=
  joinedInts_eq _ _ _ _ _

def create (s : Setup i) (fit : 4096*M i ≤ N) (budget : ℕ) (x : Trials i N budget) :=
  let p := s.ports fit x.1
  integerEval p.ix x.2 (matrix s x.1)
    (chargeInt p.q (p.bits ((s.data x.1).report x.2.1.2))
      (lockSize (J i N) (D i) (H i) (grid (depthCap (J i N) budget)) (steps i)))

lemma create_eq (s : Setup i) (fit : 4096*M i ≤ N) (budget : ℕ) (x : Trials i N budget) (j) :
    (create s fit budget x j:ℝ) = s.price fit budget x j := by
  have he := placed_eq (d:=steps i) (s.data x.1) (s.ports fit x.1) (matrix s x.1)
    (matrix_ok s x.1) (depthCap (J i N) budget) x.2 j
  exact he

def generate (fit : 4096*M i ≤ N) (len : N ≤ budget) (z : Fair (Trials i N budget)) :=
  let s := canonical i
  let x := decode (s.result fit len).live (Radix.cubicOrder i N budget) z
  create s fit budget x

theorem generate_eq (fit : 4096*M i ≤ N) (len : N ≤ budget)
    (z : Fair (Trials i N budget)) (j : J i N) :
    (generate fit len z j:ℝ) = draw fit len z j := by
  unfold generate draw
  simp only [Function.comp_apply, create_eq]
#print axioms generate_eq
end Cubic

namespace Packed
def matrix (s : Setup i) (x : X i) :=
  joinedInts (Fixed.relabeled s.order) (s.routes x.1) (s.batch x).data
lemma matrix_ok (s : Setup i) (x : X i) : RowsOf (s.data x) (matrix s x) :=
  joinedInts_eq _ _ _ _ _

def generate (hi : Fits constant L i) (ho : Fixed.factor L * Fixed.dist o ≤ L)
    (len : 5*L+1 ≤ budget) (z : Fair (Seeds i o L budget)) :=
  let s := canonical hi.1
  let v := s.makePair fixed hi ho
  let x := decode (combined v hi ho len).live (Radix.packedOrder i o L budget) z
  coupledEval (v x.1) (matrix s x.1) (groupInts (Fixed.fixed o)) x.2.1 x.2.2

theorem generate_eq (hi : Fits constant L i) (ho : Fixed.factor L * Fixed.dist o ≤ L)
    (len : 5*L+1 ≤ budget) (z : Fair (Seeds i o L budget)) (j : Site L) :
    (generate hi ho len z j:ℝ) = draw hi ho len z j := by
  let s := canonical hi.1
  let v := s.makePair fixed hi ho
  let x := decode (combined v hi ho len).live (Radix.packedOrder i o L budget) z
  exact coupledEval_eq (v x.1) _ _ (matrix_ok s x.1)
    (groupInts_eq (Fixed.fixed o) (Fixed.capacity o)) x.2.1 x.2.2 j
#print axioms generate_eq
end Packed
end
end Astra.Finite
