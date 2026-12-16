import ScanMenu

/-! Eager colour table and a concrete row interpreter. The price of
each arithmetic node includes all row scans and coefficient reads. -/
namespace Hazard.Build.Costed.Rates
open Fast Public BinaryField.Scan Recolor Packing Resolver Direct.Flat
variable {K D J : Type} {n b c : ℕ}

def grid (b : ℕ) := listMax b * fieldMax b
def rate (b : ℕ) := fee b + loop (grid b) 0 + 1
def gridTime (b : ℕ) := loop (grid b) 2

def buildEngine [DecidableEq K] [DecidableEq J] (p : Data (Fin n) K J D b)
    (arith : Expr K → Job K) :=
  let v := fill (p.mapList ×ˢ p.fieldList) (fun u => Job.mk (p.maps u.1 u.2) 1)
  let r : Engine K J := ⟨arith,fun j k => look .U (j,k) v.out⟩
  Job.mk r v.cost

theorem engine_ok [Field K] [Evaluator K] [DecidableEq K] [DecidableEq J]
    [Fintype K] [Fintype J] [Fintype D]
    (p : Data (Fin n) K J D b) (h : Adequate p) (arith : Expr K → Job K)
    (ha : ∀ x, (arith x).out = Evaluator.read x ∧ (arith x).cost ≤ x.size*fee b) :
    Correct (buildEngine p arith).out p.maps (rate b) ∧
      (buildEngine p arith).cost ≤ gridTime b := by
  let f := fun u : J × K => Job.mk (p.maps u.1 u.2) 1
  let a := p.mapList ×ˢ p.fieldList
  have cap : a.length ≤ grid b := by
    unfold a
    rw [List.length_product]
    exact Nat.mul_le_mul (h.nm.length_le_card.trans h.mapsBound) (h.nf.length_le_card.trans h.small)
  have L := fill_spec a f 1 (fun _ => le_rfl)
  refine ⟨⟨Nat.succ_pos _,fun x => ?_,fun j k => ?_⟩,L.2.trans (loop_le cap le_rfl)⟩
  · have H : fee b ≤ rate b := (Nat.le_add_right _ _).trans (Nat.le_succ _)
    exact ⟨(ha x).1,(ha x).2.trans (Nat.mul_le_mul_left _ H)⟩
  · have H : loop (grid b) 0 ≤ rate b := (Nat.le_add_left _ _).trans (Nat.le_succ _)
    exact ⟨fill_eq a f .U (j,k) (List.mem_product.mpr ⟨h.allMaps j,h.allField k⟩),
      (look_le Color.U (j,k) (fill a f).out).trans ((loop_le (L.1.le.trans cap) le_rfl).trans H)⟩

def rowEval (x : Expr (Alphabet b)) := Job.mk (compute x) (rowsCost (b:=b) x)

theorem rowEval_ok (x : Expr (Alphabet b)) :
    (rowEval x).out = Evaluator.read x ∧ (rowEval x).cost ≤ x.size*fee b :=
  ⟨rfl,compute_cost _⟩

end Hazard.Build.Costed.Rates
