import MessageRows

/-! Construct all state indices, points, coefficient vectors and
optional messages from the explicit field and dimension lists. -/
namespace Hazard.Build.Costed.Rates
open Fast Public BinaryField.Scan Recolor Packing Resolver Direct.Flat
variable {K D J : Type} {n b c : ℕ} [Field K] [DecidableEq K] [DecidableEq D]
    [DecidableEq J] (p : Data (Fin n) K J D b)

def catalogs :=
  let v := rawValues p
  let s := rawPoints (b:=b) v.out
  let a := rawCoeff p
  let d := rawReplies (b:=b) a.out
  let m := pairUp v.out p.mapList (fun x y => Job.mk (x,y) 1)
  Job.mk (m.out,s.out,d.out) (v.cost+s.cost+a.cost+d.cost+m.cost)

def catTime (b : ℕ) :=
  valueClock b + pointClock b + coeffClock b + reportClock b +
    pairTime (vectorMax b) (listMax b) 1

variable [Fintype K] [Fintype D] [Fintype J] {p}

omit [DecidableEq J] in
theorem catalogs_ok (h : Adequate p) (pos : 1 ≤ b) :
    (catalogs p).out = (indices p,sends p,replies p) ∧ (catalogs p).cost ≤ catTime b := by
  obtain ⟨eq,hv⟩ := value_cost h
  obtain ⟨es,hs⟩ := point_cost h
  obtain ⟨ed,hd⟩ := reply_cost h pos
  have H := pair_le (values p) p.mapList (fun x y => Job.mk (x,y) 1) 1 (by intros;exact le_rfl)
  have he := H.trans (pair_mono (value_length h) (h.nm.length_le_card.trans h.mapsBound) le_rfl)
  simp only [catalogs,eq,coeff_eq,es,ed]
  constructor
  · rw [pair_eq]
    change (List.map id (values p ×ˢ p.mapList),sends p,replies p) = _
    rw [List.map_id];rfl
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hv hs)
      (coeff_cost h pos)) hd) he

def store (p : Data (Fin n) K J D b) (xs : Fin n → List (List D)) (r : Engine K J) :=
  let v := catalogs p
  let a := cache (List.finRange n) v.out.1 v.out.2.1 v.out.2.2 (fun _ => 0,p.start)
    (paint r xs) (ask r p xs)
  Job.mk (v.out.1,a.out) (v.cost + a.cost)

def storeTime (n b c : ℕ) :=
  catTime b + cacheTime n (palette b) (msgSlots b) (msgSlots b) (paintTime b*c) (askTime b c)

theorem store_ok [Evaluator K] (h : Adequate p) (pos : 1 ≤ b) (r : Engine K J)
    (ok : Correct r p.maps c) (xs : Fin n → List (List D))
    (hx : ∀ i, Spells b (p.name i) (xs i)) :
    (store p xs r).out = (indices p,menu p) ∧ (store p xs r).cost ≤ storeTime n b c := by
  obtain ⟨eq,hc⟩ := catalogs_ok h pos
  obtain ⟨_,u,v,_⟩ := menu_sound h
  have sm := menu_small h
  simp only [store,eq]
  refine ⟨congrArg (Prod.mk (indices p)) ?_,Nat.add_le_add hc ?_⟩
  · exact cache_eq (menu p) _ _ _ _ List.mem_finRange (indices_all h) u v
      (fun z => (paint_ok p h ok xs hx z).1) (fun t => (ask_ok p h ok xs hx t).1)
  · exact cache_le _ _ _ _ _ _ _ _ _ _ _ _ _ List.length_finRange.le (index_bound h) sm.1 sm.2
      (fun z => (paint_ok p h ok xs hx z).2) (fun t => (ask_ok p h ok xs hx t).2)

end Hazard.Build.Costed.Rates
