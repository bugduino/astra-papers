import PairDependent

/-! Each block receives its own enumeration of local hashes. The
product bound uses the sum of loads, not the number of groups times
the largest load. -/
namespace Hazard.Machine
open Cell Build Tables Packing Costed.ScheduleRows
variable {I : Type} {t : Task I} {x : Access t compiler}
    {v : ∀ i, Profile (x i).k (x i).width}

def locals (x : Case) := lists (enough x.n)
def localSet (x : Case) := support (locals x)
def choiceCode {x : Case} {v : Profile x.k x.width} (c : Choices (localSet x) v) :=
  array (fun j => vector index (c j).val)

theorem width_count : Count compiler Case.width := countN.width
theorem width_le : Fits compiler (fun x => 2^x.width) :=
  (liftSmall (poly_width 1)).mono fun x =>
    Nat.pow_le_pow_right (by decide) (by rw [pow_one];exact Nat.le_succ _)
theorem width_pos (x : Case) : 0 < x.width := Nat.succ_pos _
theorem group_count : Count compiler (fun x => x.k/x.width+1) :=
  (countK.div width_count width_pos).succ

theorem panel_program {j : ∀ i, Group (x i).k (x i).width}
    (h : Runs t (fun i => loadCode (v i))) (u : Runs t (fun i => index (j i))) :
    Runs t (fun i => series (fun c => vector index c.val)
      (panel (locals (x i)) ((v i).val (j i)).val)) ∧
    Fits t (fun i => (panel (locals (x i)) ((v i).val (j i)).val).length) := by
  let w (i : I) := ((v i).val (j i)).val
  have P : Count t (fun i => (j i).val) :=
    ⟨u,(group_count.bound.pull x).mono fun _ => (j _).isLt.le⟩
  have le (i : I) : w i ≤ (x i).k := Nat.le_of_lt_succ ((v i).val _).isLt
  have W : Count t w := ⟨Runs.coordinate (x:=fun i => (v i).val)
    (e:=fun _ => index) h j P,(countK.bound.pull x).mono le⟩
  have H := local_maps_program (countN.pull x) (fun i => enough (x i).n) (width_count.pull x)
    (width_le.pull x) W (((exp_bound 32).pull x).mono fun _ =>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (le _)))
  constructor
  · apply H.cast
    intro i
    simp only [panel,locals,series,maps,List.map_map,Function.comp_def,w]
    exact congrArg line (List.attach_map_val (f:=fun f => vector index f)).symm
  · apply ((exp_bound 48).pull x).mono
    intro i
    simp only [panel,locals,List.length_map,List.length_attach]
    exact (lists_bound _ _).2.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (le i)))

theorem supply_program (h : Runs t (fun i => loadCode (v i))) :
    Runs t (fun i => series (choiceCode (x:=x i) (v:=v i))
      (supply (locals (x i)) (v i)).out) := by
  let xs (i : I) := List.finRange ((x i).k / (x i).width+1)
  let a (i : I) (j : Group (x i).k (x i).width) := panel (locals (x i)) ((v i).val j).val
  let d (i : I) (j : Group (x i).k (x i).width) (c : ↥(localSet (x i) ((v i).val j).val)) :=
    vector index c.val
  have L (i : I) : ((xs i).pi (a i)).length ≤ 2^(48*(x i).k) := by
    have H := (supply_ok (locals (x i)) (v i) (lists_bound _)).1
    simpa only [supply,Costed.collect_eq,cross_eq,List.length_map] using H
  have pos (i) (j) : 0 < (a i j).length := by
    simp only [a,panel,List.length_map,List.length_attach]
    exact (lists_bound _ _).1
  have G := group_count.pull x
  have U := Runs.choices (v:=a) (d:=d) (l:=xs) (e:=fun _ => index) (Runs.range G)
    (by simpa [xs] using G.bound) (fun _ => List.nodup_finRange _) pos
    (((exp_bound 48).pull x).mono L)
    (fun b j V => panel_program (x:=x.comp b) (v:=fun i => v (b i)) (j:=j) (h.pull b) V)
  apply U.cast
  intro i
  simp only [supply,Costed.collect_eq,cross_eq,series,List.map_map]
  apply congrArg line
  apply List.map_congr_left
  intro z _
  rw [drow_all (d i) (xs i) List.mem_finRange z]
  simp only [series,choiceCode,array,List.ofFn_eq_map,Function.comp_apply,xs,d]

#print axioms supply_program

end Hazard.Machine
