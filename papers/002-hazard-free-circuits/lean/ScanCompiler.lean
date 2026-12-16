import NameTable
import FieldList

/-! Resolve the public table with measured messages, field rows and colour lookups. -/
namespace Hazard.Build.Costed.Rates
open Fast Public Resolver Direct.Flat Direct Packing Emit BinaryField.Scan
variable {n b k : ℕ}

section
variable {K D J : Type} [Field K] [DecidableEq K] [DecidableEq D] [DecidableEq J] [Fintype D]

def measured (q : Data (Fin n) K J D b) (xs : Fin n → List (List D)) (a : Expr K → Job K) :=
  let r := buildEngine q a
  let t := store q xs r.out
  Job.mk t.out (t.cost+r.cost+fieldSetup b)

theorem measured_ok [Fintype K] [Fintype J] [Evaluator K]
    (q : Data (Fin n) K J D b) (ok : Adequate q) (pos : 1 ≤ b)
    (xs : Fin n → List (List D)) (hx : ∀ i, Spells b (q.name i) (xs i))
    (a : Expr K → Job K)
    (ha : ∀ x, (a x).out = Evaluator.read x ∧ (a x).cost ≤ x.size*fee b) :
    (measured q xs a).out = (indices q,menu q) ∧
    (measured q xs a).cost ≤ storeTime n b (rate b)+gridTime b+fee b := by
  have E := engine_ok q ok a ha
  have H := store_ok ok pos _ E.1 xs hx
  exact ⟨H.1,Nat.add_le_add (Nat.add_le_add H.2 E.2) (fieldSetup_le b)⟩
end

def runKit (sz : n ≤ 2^(2^b))
    (p : ((concreteKit sz).J → (concreteKit sz).K → Recolor.Color) ×
      (Fin n → List (List (Fin (Naming.radix (b+1)))))) :=
  let kit := concreteKit sz
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  letI : Evaluator kit.K := inferInstanceAs (Evaluator (Alphabet b))
  measured {kit.data with maps := p.1} p.2 (rowEval (b:=b))

def withField (sz : n ≤ 2^(2^b)) (ys : List (Alphabet b)) :=
  let kit := concreteKit sz
  letI := kit.eqK
  let fs := buildMaps (show List kit.K from ys) (b+1)
  let p : kit.J → kit.K → Recolor.Color :=
    fun i => fs.out[i.val]?.getD (fun _ => .U)
  let v := book n (b+1) (Naming.radix (b+1))
  let a := runKit sz (p,v.out)
  BinaryField.Scan.Job.mk a.out (a.cost+(fs.cost+v.cost))

def runMenu (sz : n ≤ 2^(2^b)) :=
  let v := Listing.build (field b)
  let a := withField sz v.out
  Job.mk a.out (a.cost+v.cost)

def listingBound (b : ℕ) := (field b).d+1+count (field b).d

def price (n b : ℕ) := storeTime n b (rate b)+gridTime b+fee b+
  (mapsTime (b+1) (32*(b+1)^5)+priceBook n (b+1) (Naming.radix (b+1))) + Listing.time (listingBound b)

private theorem surcharge {M T : Type} (f : M → Job T) {x y : M} (e : x = y)
    {t : T} {c d k : ℕ} (u : d ≤ k) (v : (f y).out = t ∧ (f y).cost ≤ c) :
    (f x).out = t ∧ (f x).cost+d ≤ c+k :=
  e.symm ▸ (show (f y).out = t ∧ (f y).cost+d ≤ c+k from ⟨v.1,Nat.add_le_add v.2 u⟩)

set_option maxHeartbeats 200000 in
theorem run_spec (sz : n ≤ 2^(2^b)) (pos : 1 ≤ b) :
    let kit := concreteKit sz
    letI := kit.field
    letI := kit.eqK
    letI := kit.eqD
    (runMenu sz).out = (indices kit.data,menu kit.data) ∧ (runMenu sz).cost ≤ price n b := by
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
  have hc := (maps_le _ ok.nf ok.allField (b+1)).trans
    (maps_mono le_rfl (ok.nf.length_le_card.trans ok.small))
  have H := measured_ok kit.data ok pos (kitTerms b) (concreteNames sz)
    (rowEval (b:=b)) (rowEval_ok (b:=b))
  have B := book_ok (Naming.radix_spec (Nat.succ_pos b)).2.1 n
  have Z := surcharge (runKit sz) (congrArg₂ Prod.mk he B.1) (Nat.add_le_add hc B.2) H
  have E : (Listing.build (field b)).out = kit.data.fieldList := Listing.build_eq _
  have P : (Listing.build (field b)).cost ≤ Listing.time (listingBound b) :=
    Listing.build_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  simp only [runMenu,E]
  exact ⟨Z.1,Nat.add_le_add Z.2 P⟩

theorem price_small : Small (fun x => price x.n (Packing.width x.n)) := by
  have two : Small (fun x => 2^(Packing.width x.n+1)) := by
    simpa only [one_mul] using width_exp 1
  have one := number 1
  have count := (width_exp 17).times fld_small
  have r := (fee_small.add (loop_small count (number 0))).add one
  have v := width_exp 20
  have l := width_exp 17
  have cat := msg_small.add ((loop_small (v.times l) one).add (loop_small v (loop_small l (number 3))))
  have paint := ((expr_small two (expr_small (width_small.power 2) one)).add one).times r
  have cr : Small (fun x => Expr.curveTime (Packing.width x.n)) :=
    dominated action_small (fun _ => curve_limit _)
  have pay := (action_small.times r).add ((loop_small width_small ((cr.times r).add one)).add one)
  have pal := width_exp 37
  have m := message_size.times message_size
  have rows := pal.times (smallN.times ((number 3).times (m.times m)))
  have table := (loop_small (pal.times smallN) (paint.add one)).add
    (loop_small rows (pay.add one))
  have z := (((cat.add table).add (loop_small count (number 2))).add fee_small).add
    (maps_small.add book_small)
  exact z.add (Listing.time_small ((degree_small.1.add one).add degree_small.2))

end Hazard.Build.Costed.Rates
