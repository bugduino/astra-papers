import PairParts

/-! A single schedule program for all n,k. -/
namespace Hazard.Machine
open Cell Build Tables Packing Costed.ScheduleRows

def schedule : Schedules := fun x => ⟨mainList x,fun f =>
  (loadsList x.k x.width).flatMap fun v =>
    (supply (locals x) v).out.map (routeFor x f v)⟩

theorem schedule_valid (x : Case) : (schedule x).Valid := by
  have H (i) : Local x.n x.width i (localSet x i) := by
    unfold localSet locals
    rw [lists_eq (width_pos x)]
    exact (smallHashes x.n x.width (width_pos x) (enough x.n) i).property
  refine ⟨(hashes _ _ x.pos x.le).property.2,?_,?_⟩
  · intro f S hs
    let a := coarse x.width f
    let v := profileOf a S hs
    obtain ⟨c,hc⟩ := bob a S (localSet x) H v (fun _ => rfl)
    exact ⟨routeFor x f v c,List.mem_flatMap.mpr ⟨v,loadsList_all v,
      List.mem_map.mpr ⟨c,supply_all _ v c,rfl⟩⟩,
      relabel_load (rawLabels v (width_pos x)) _ _ hc⟩
  · intro f p hp S inj
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
    exact relabel_load (rawLabels v (width_pos x)) _ _ (alice f S inj (width_pos x) c)

theorem schedule_small (x : Case) : (schedule x).Small := by
  refine ⟨(hashes _ _ x.pos x.le).property.1,?_⟩
  intro f
  simp only [schedule,List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (2^(48*x.k)) ?_).trans ?_
  · intro t h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    rw [List.length_map]
    exact (supply_ok _ _ (lists_bound _)).1
  · rw [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (loadsList_length _ _)

theorem schedule_program : Sched schedule := by
  refine ⟨schedule_valid,schedule_small,hashes_program,
    (liftSmall hash_size).mono (fun x => (schedule_small x).1),?_⟩
  intro J s x f F
  have B := liftSmall profile_size
  have H := loads_program countK width_count width_pos B
  refine ⟨?_,((B.times (exp_bound 48)).pull x).mono fun _ => (schedule_small _).2 _⟩
  have L : Fits compiler (fun i => (loadsList i.k i.width).length) :=
    B.mono fun _ => loadsList_length _ _
  apply Runs.flat _ (H.pull x) (L.pull x)
  intro K r a v _ h
  have U := supply_program (x:=x.comp a) (v:=v) h
  have V : Fits r (fun i => (supply (locals (x (a i))) (v i)).out.length) :=
    ((exp_bound 48).pull (x.comp a)).mono fun _ => (supply_ok _ _ (lists_bound _)).1
  refine ⟨?_,by simpa only [List.length_map] using V⟩
  apply Runs.map _ U V
  intro M w b c _ C
  exact route_program (x:=(x.comp a).comp b) (v:=fun i => v (b i)) (c:=c)
    (f:=fun i => f (a (b i))) ((F.pull a).pull b) (h.pull b) C

#print axioms schedule_program

end Hazard.Machine
