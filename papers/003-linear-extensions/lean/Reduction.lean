import GraphSigns
import GraphOrder
import Families

/-!
Sign preservation for the generated posets. All comparisons refer to
bijections onto the initial segment of the natural numbers. The final
theorem starts from two fixed polynomial-clock witness machines on x.
-/
namespace Study003
noncomputable section
open Classical Graph Graph.Alloc Orders Compiler Link

def extensions {V : Type} [Fintype V] (R : V → V → Prop) :=
  Fintype.card (Ext R (Fintype.card V))

/-- The order, the two elements and the signed count are shared by all
four tests. In the first two the larger count is for the leaf below y. -/
structure ExactTests {V : Type} [Fintype V] (R : V → V → Prop) (x y : V)
    (tie positive : Prop) : Prop where
  common : HeightTwo R
  left : HeightTwo (leaf R x)
  right : HeightTwo (leaf R y)
  distinct : x ≠ y
  maximal : (∀ a, ¬R x a) ∧ (∀ a, ¬R y a)
  leafEq : extensions (leaf R y) = extensions (leaf R x) ↔ tie
  leafGT : extensions (leaf R y) > extensions (leaf R x) ↔ positive
  probEq : prob R x y = 1/2 ↔ tie
  probGT : prob R x y > 1/2 ↔ positive

namespace Graph.Alloc
variable {ι : Type} [Fintype ι] {bs : List (Block ι)}

theorem exact_tests (s : ι) (hn : Normal bs) {tie positive : Prop}
    (ht : gap s bs = 0 ↔ tie) (hg : gap s bs > 0 ↔ positive) :
    ExactTests (Q bs s) (p bs s false) (p bs s true) tie positive := by
  letI : DecidableEq (I bs) := Classical.typeDecidableEq _
  obtain ⟨h0,h1,ne,m,_⟩ := three_orders hn s
  obtain ⟨e,g,u,v⟩ := Graph.tests (Alloc.covered hn s) (actual_evidence bs s)
  refine ⟨h0,h1 false,h1 true,ne,⟨m false,m true⟩,?_,?_,u.trans ht,v.trans hg⟩
  · rw [extensions,extensions,Fintype.card_option]
    exact e.trans ht
  · rw [extensions,extensions,Fintype.card_option]
    exact g.trans hg

end Graph.Alloc

theorem circuits {n m k l : ℕ} (a : Gates.Circuit n m) (b : Gates.Circuit k l)
    (i : Fin m) (j : Fin l) :
    let bs := output a b i j
    let s := sign a b i j
    ExactTests (Q bs s) (p bs s false) (p bs s true)
      (Fintype.card (a.Accepted i) = Fintype.card (b.Accepted j))
      (Fintype.card (a.Accepted i) > Fintype.card (b.Accepted j)) :=
  exact_tests _ (output_normal a b i j) (comparison a b i j).1 (comparison a b i j).2

#print axioms circuits

namespace Tape.Family

variable (a b : Family)

def vertices (n : ℕ) := 25 + 770 * (4 * a.size b n)

/-- Both tests on a single, explicitly defined family of connected
height-two orders. This is a polynomial output-size bound. -/
theorem reduction :
    Poly (a.vertices b) ∧ ∀ x : List Bool,
      let bs := a.rows b x
      let s := a.selector b x
      Fintype.card (Vertex bs s) ≤ a.vertices b x.length ∧
        ExactTests (Q bs s) (p bs s false) (p bs s true)
          (a.accepted x = b.accepted x) (a.accepted x > b.accepted x) := by
  refine ⟨(Poly.const 25).add ((Poly.const 770).mul ((Poly.const 4).mul (a.size_poly b))),?_⟩
  intro x
  obtain ⟨hn,_,hl,ht,hg⟩ := (a.tests b).2 x
  refine ⟨(Alloc.size hn _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hl) _),
    exact_tests _ hn (ht.trans ?_) (hg.trans ?_)⟩
  · rw [signed,sub_eq_zero]
    norm_cast
  · rw [signed,gt_iff_lt,sub_pos]
    norm_cast

#print axioms reduction
end Tape.Family

end
end Study003
