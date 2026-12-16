import ResolverTests

/-! Search cost counts arithmetic operations, comparisons and table
calls. The cost of implementing a table call is separate. -/
namespace Hazard.Build.Resolver
open Fast Recolor BinaryField.Scan
variable {K J : Type} {b c l : ℕ} [Field K] [DecidableEq K] [Evaluator K]

def validityTime (b c : ℕ) := Expr.loop b (Expr.coeffTime b+c+1+1)
def sideTime (b : ℕ) := Expr.loop b (Expr.coeffTime b+Expr.coeffTime b+3+1)
def visitTime (b c : ℕ) := c+sideTime b+sideTime b+4
def searchTime (b c l : ℕ) :=
  validityTime b c+validityTime b c+Expr.loop l (visitTime b c)+2

theorem validity_le (x : Fast.Report K b) (nodes : Slot b → K) (m : K → Expr K)
    (hm : ∀ t, (m t).size ≤ c) (v : Bool) :
    (entries x (different nodes m v)).cost ≤ validityTime b c := by
  apply entries_le
  intro i a
  exact Nat.add_le_add_right (Nat.add_le_add (Expr.coeff_le _ _) (hm _)) _

omit [DecidableEq K] in
theorem side_le (x : Fast.Report K b) (maps : J → K → Color) (old : J)
    (nodes : Slot b → K) (u : K × J) :
    (entries x (compare maps old nodes u)).cost ≤ sideTime b := by
  apply entries_le
  intro i a
  exact Nat.add_le_add_right (Nat.add_le_add (Expr.coeff_le _ _) (Expr.coeff_le _ _)) _

omit [DecidableEq K] in
theorem accept_le (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (m : K → Expr K) (hm : ∀ t, (m t).size ≤ c)
    (msg : Bool → Fast.Report K b) (u : K × J) :
    (accept maps old owner nodes m msg u).cost ≤ visitTime b c := by
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (hm _)
    (side_le _ _ _ _ _)) (side_le _ _ _ _ _)) _

theorem search_le (maps : J → K → Color) (old : J) (owner : Color)
    (nodes : Slot b → K) (m : K → Expr K) (hm : ∀ t, (m t).size ≤ c)
    (msg : Bool → Fast.Report K b) (order : List (K × J)) (hl : order.length ≤ l) :
    (search maps old owner nodes m msg order).cost ≤ searchTime b c l := by
  have ha := validity_le (msg true) nodes m hm true
  have hd := validity_le (msg false) nodes m hm false
  have hh := (tests _ order _ (accept_le maps old owner nodes m hm msg)).2.trans
    (Expr.loop_mono hl le_rfl)
  simp only [search,searchTime]
  split <;> first | simp only; omega | split <;> simp only <;> omega


end Hazard.Build.Resolver
