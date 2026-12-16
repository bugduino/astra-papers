import Witness
import Agreement

/-!
Certificate counts for the two tests on an actual list of neighbor lists.
The verifier bounds are on circuit width and witness length. They do not
assume that the extension counts are given, and need no grid promises.
-/
namespace Study003.Witness
noncomputable section
open Compiler Graph Orders
variable {U : Type} [Fintype U] (rs : Rows U) (p q : U)

def baseOrder := twoLevels (Rel rs)
def vertices := Fintype.card (Fin rs.length ⊕ U)

def leafTest : Verifier := (matrix (leaf (baseOrder rs) (.inr p))).verifier
def orderTest : Verifier :=
  (matrix (requireBefore (baseOrder rs) (.inr p) (.inr q))).verifier

theorem leaf_count_bound :
    (leafTest rs p).Bounded (bound (vertices rs + 1)) ∧
    (leafTest rs p).count = leafNumber rs p :=
  leaf_verifier (baseOrder rs) (.inr p)

theorem order_count_bound :
    (orderTest rs p q).Bounded (bound (vertices rs)) ∧
    (orderTest rs p q).count = beforeCount (baseOrder rs) (.inr p) (.inr q) :=
  order_verifier (baseOrder rs) (.inr p) (.inr q)

/-- Match the order of subtraction in the two tests. The leaf is on q
in the positive term. The order event puts p before q. -/
def leafGap : ℤ := ((leafTest rs q).count : ℤ) - (leafTest rs p).count
def orderGap : ℤ := ((orderTest rs p q).count : ℤ) - (orderTest rs q p).count

theorem membership (h : p ≠ q) :
    (leafNumber rs q = leafNumber rs p ↔ leafGap rs p q = 0) ∧
    (leafNumber rs q > leafNumber rs p ↔ leafGap rs p q > 0) ∧
    (probability rs p q = 1/2 ↔ orderGap rs p q = 0) ∧
    (probability rs p q > 1/2 ↔ orderGap rs p q > 0) := by
  have hn : (Sum.inr p : Fin rs.length ⊕ U) ≠ .inr q := by simpa using h
  have tests := probability_tests (baseOrder rs) hn (two_level_ext (Rel rs))
  change (probability rs p q = 1/2 ↔ _) ∧ (probability rs p q > 1/2 ↔ _) at tests
  rw [leafGap, orderGap, (leaf_count_bound rs p).2, (leaf_count_bound rs q).2,
    (order_count_bound rs p q).2, (order_count_bound rs q p).2,
    tests.1,tests.2]
  simp only [sub_eq_zero,gt_iff_lt,sub_pos]
  norm_cast

#print axioms leaf_count_bound
#print axioms order_count_bound
#print axioms membership
end
end Study003.Witness
