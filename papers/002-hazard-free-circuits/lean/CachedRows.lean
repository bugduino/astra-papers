import CachePlan

/-! Plug the measured maps and answer table into the numbered gate
generator. The field, dimensions, names and messages are determined by
n and k, and are independent of the source gates. -/
namespace Hazard.Build.Costed
open Fast Public Resolver Direct.Flat Direct Packing Emit
variable {n b k : ℕ}

def makeKit (sz : n ≤ 2^(2^b)) (p : (concreteKit sz).J → (concreteKit sz).K → Recolor.Color) :=
  let kit := concreteKit sz
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  letI : Evaluator kit.K := inferInstanceAs (Evaluator (Alphabet b))
  makeCache {kit.data with maps := p} (kitTerms b)

def makeMenu (sz : n ≤ 2^(2^b)) :=
  let kit := concreteKit sz
  letI := kit.eqK
  let fs := buildMaps kit.data.fieldList (b+1)
  let p : kit.J → kit.K → Recolor.Color :=
    fun i => fs.out[i.val]?.getD (fun _ => .U)
  let a := makeKit sz p
  BinaryField.Scan.Job.mk a.out (a.cost+fs.cost)

def perMenu (n b : ℕ) := allowance n b+mapsTime (b+1) (32*(b+1)^5)

theorem menu_spec (sz : n ≤ 2^(2^b)) :
    let kit := concreteKit sz
    letI := kit.field
    letI := kit.eqK
    letI := kit.eqD
    (makeMenu sz).out = menu kit.data ∧ (makeMenu sz).cost ≤ perMenu n b := by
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
  have H := make_spec kit.data ok (kitTerms b) (concreteNames sz)
  change (makeKit sz _).out = _ ∧ (makeKit sz _).cost + fs.cost ≤ _
  rw [he]
  exact ⟨H.1,Nat.add_le_add H.2 hc⟩

theorem menu_small_cost : Small (fun x => perMenu x.n (Packing.width x.n)) :=
  allowance_small.add maps_small

def cached (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :=
  let kit := concreteKit (enough n)
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  let t := makeMenu (enough n)
  let sc := (Tables.scheduleFor n k hk hn).val
  BinaryField.Scan.Job.mk (finish (assembleRows sc t.out (indices kit.data) src)) t.cost

theorem cached_eq (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :
    (cached n k hk hn src).out = emit n k hk hn src ∧
    (cached n k hk hn src).cost ≤ perMenu n (Packing.width n) := by
  refine ⟨?_,(menu_spec (enough n)).2⟩
  rw [← emit_eq]
  simp only [cached,(menu_spec (enough n)).1]
  rfl

end Hazard.Build.Costed
