import ReadLevels

/-! The colour and answer readers use the same lists as the measured
table construction, including the actual search order of every row. -/
namespace Hazard.Build.Costed.Reads
open Fast Public Direct.Flat Direct Packing Emit Recolor BinaryField.Scan Resolver Rates
variable {K D J : Type} {n b c : ℕ}

section
variable [Field K] [DecidableEq K] [DecidableEq J] [DecidableEq D] [Fintype D]

abbrev Matchers (K D J : Type) (n b : ℕ) :=
  Keys.Tests (Fin n) ((D → K) × J) (Points D K b) (Fast.Report K b) n b

def reader (tests : Matchers K D J n b) (p : Data (Fin n) K J D b) (xs : Fin n → List (List D)) (r : Engine K J) :=
  let v := catalogs p
  fromRows tests (List.finRange n) v.out.1 v.out.2.1 v.out.2.2 (Rates.paint r xs) (ask r p xs)

theorem reader_ok [Fintype K] [Fintype J] [Evaluator K] {p : Data (Fin n) K J D b}
    (tests : Matchers K D J n b) (h : Adequate p) (pos : 1 ≤ b) (r : Engine K J) (ok : Rates.Correct r p.maps c)
    (xs : Fin n → List (List D)) (hx : ∀ i, Spells b (p.name i) (xs i)) :
    Correct (reader tests p xs r) (menu p) (probeTime n b) := by
  obtain ⟨eq,_⟩ := catalogs_ok h pos
  have sm := menu_small h
  have H := rows_correct tests (List.finRange n) (indices p) (sends p) (replies p)
    (fun _ => 0,p.start) (Rates.paint r xs) (ask r p xs)
    List.length_finRange.le (index_bound h) sm.1 sm.2
  have E := (store_ok h pos r ok xs hx).1
  simp only [store,eq,Prod.mk.injEq,true_and] at E
  simp only [reader,eq]
  rw [E] at H
  exact H
end

def kitReader (sz : n ≤ 2^(2^b))
    (p : ((concreteKit sz).J → (concreteKit sz).K → Recolor.Color) ×
      (Fin n → List (List (Fin (Naming.radix (b+1)))))) :=
  let kit := concreteKit sz
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  letI : Evaluator kit.K := inferInstanceAs (Evaluator (Alphabet b))
  let q := {kit.data with maps := p.1}
  reader (Keys.kitTests sz) q p.2 (buildEngine q (rowEval (b:=b))).out

def readMenu (sz : n ≤ 2^(2^b)) :=
  let kit := concreteKit sz
  letI := kit.eqK
  let fs := buildMaps kit.data.fieldList (b+1)
  let p : kit.J → kit.K → Recolor.Color :=
    fun i => fs.out[i.val]?.getD (fun _ => .U)
  let v := book n (b+1) (Naming.radix (b+1))
  kitReader sz (p,v.out)

set_option maxHeartbeats 200000 in
theorem read_ok (sz : n ≤ 2^(2^b)) (pos : 1 ≤ b) :
    let kit := concreteKit sz
    letI := kit.field
    letI := kit.eqK
    letI := kit.eqD
    Correct (readMenu sz) (menu kit.data) (probeTime n b) := by
  let kit := concreteKit sz
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  letI := kit.sizeK
  letI := kit.sizeJ
  letI : Evaluator kit.K := inferInstanceAs (Evaluator (Alphabet b))
  have ok : Adequate kit.data := kit.good
  let fs := buildMaps kit.data.fieldList (b+1)
  have he : (fun i : kit.J => fs.out[i.val]?.getD (fun _ => Recolor.Color.U)) =
      kit.data.maps := by
    funext i
    have e : fs.out = Greedy.maps (b+1) kit.data.fieldList :=
      maps_eq _ ok.nf ok.allField _
    have valid : i.val < (Greedy.maps (b+1) kit.data.fieldList).length := i.isLt
    rw [e,List.getElem?_eq_getElem valid]
    rfl
  have E := engine_ok kit.data ok (rowEval (b:=b)) (rowEval_ok (b:=b))
  have H := reader_ok (Keys.kitTests sz) ok pos _ E.1 (kitTerms b) (concreteNames sz)
  have B := book_ok (Naming.radix_spec (Nat.succ_pos b)).2.1 n
  have good : Correct (kitReader sz (kit.data.maps,kitTerms b)) (menu kit.data)
      (probeTime n b) := H
  exact (congrArg (fun q => Correct (kitReader sz q) (menu kit.data) (probeTime n b))
    (congrArg₂ Prod.mk he B.1)).mpr good

end Hazard.Build.Costed.Reads
