import ResolverCurve

/-! Supply expression values by reading the bit interpreter's output.
The interpreted field value occurs only in proofs. -/
namespace Hazard.Build.Resolver
open BinaryField BinaryField.Scan
variable {m : Modulus}

def fromRow (d : ℕ) (xs : Row) : BinaryField.Word d := fun j => (read xs j).out

theorem fromRow_eq {d : ℕ} (a : BinaryField.Word d) : fromRow d (row a) = a := by
  funext j
  rw [fromRow,read_eq,bit,dif_pos j.isLt]

def compute (e : Expr (Elem m)) : Elem m :=
  let v := e.run.out
  ⟨fromRow m.d v,by
    dsimp only [v]
    rw [Expr.run_eq,fromRow_eq]
    exact e.eval.small⟩

theorem compute_eq (e : Expr (Elem m)) : compute e = e.eval := by
  have he : (compute e).raw = e.eval.raw := by
    simp only [compute,Expr.run_eq,fromRow_eq]
  generalize compute e = a, e.eval = b at *
  cases a; cases b
  simp_all

class Evaluator (K : Type) [Field K] where
  read : Expr K → K
  sound : ∀ e, read e = e.eval

instance (m : Modulus) : Evaluator (Elem m) := ⟨compute,compute_eq⟩

def rowTime (d : ℕ) := Expr.price d + loop (d+1) (d+2)

theorem compute_cost (e : Expr (Elem m)) :
    e.run.cost + loop (m.d+1) (m.d+2) ≤ e.size * rowTime m.d := by
  have pos : 1 ≤ e.size := by cases e <;> simp only [Expr.size] <;> omega
  rw [rowTime,mul_add]
  exact Nat.add_le_add (Expr.run_bound e) (Nat.le_mul_of_pos_left _ pos)

theorem read_bound (e : Expr (Elem m)) (i : ℕ) :
    (read e.run.out i).cost ≤ m.d+2 := by
  rw [Expr.run_eq]
  simpa only [row,List.length_ofFn] using (read_spec (row e.eval.raw) i).2

end Hazard.Build.Resolver
