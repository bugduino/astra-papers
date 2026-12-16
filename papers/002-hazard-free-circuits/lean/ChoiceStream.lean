import ProfileStream
import Mathlib.Data.List.Pi

/-! Dependent choices of local hashes. Generate the list directly
from the individual families, before sorting or removing duplicates. -/
namespace Hazard.Build.Costed.ScheduleRows
open Fast Public Packing Tables BinaryField.Scan
variable {n k b : ℕ} {I : Type} [DecidableEq I] {D : I → Type}

def crossRows (v : ∀ i, List (D i)) :
    (is : List I) → Job (List (∀ i, i ∈ is → D i))
  | [] => ⟨[List.Pi.nil D],1⟩
  | i :: is =>
    let t := crossRows v is
    let a := pairUp (v i) t.out (fun y z => Job.mk (List.Pi.cons i is y z) 1)
    ⟨a.out,t.cost+a.cost+1⟩

theorem cross_eq (v : ∀ i, List (D i)) (is : List I) :
    (crossRows v is).out = List.pi is v := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [crossRows,List.pi_cons]
    simp only [pair_eq,ih]
    change List.map _ ((v i).flatMap fun x => (is.pi v).map fun y => (x,y)) = _
    simp [List.map_flatMap,Function.comp_def]

theorem cross_len (v : ∀ i, List (D i)) (is : List I) :
    (List.pi is v).length = (is.map fun i => (v i).length).prod := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [← cross_eq,crossRows]
    simp only [pair_eq,List.length_map,List.length_product,cross_eq,ih,List.map_cons,List.prod_cons]

def crossTime (m u : ℕ) := 1+m*(pairTime u u 1+1)

theorem cross_le (v : ∀ i, List (D i)) (is : List I) (u : ℕ)
    (pos : ∀ i, 0 < (v i).length) (sz : (List.pi is v).length ≤ u) :
    (crossRows v is).cost ≤ crossTime is.length u := by
  induction is with
  | nil => simp [crossRows,crossTime]
  | cons i is ih =>
    rw [cross_len,List.map_cons,List.prod_cons,← cross_len] at sz
    have pp : 0 < (List.pi is v).length := by
      rw [cross_len]
      have P (l : List I) : 0 < (l.map fun i => (v i).length).prod := by
        induction l with
        | nil => simp
        | cons j l H => simpa only [List.map_cons,List.prod_cons] using Nat.mul_pos (pos j) H
      exact P is
    have h := (Nat.le_mul_of_pos_left _ (pos i)).trans sz
    have l := (Nat.le_mul_of_pos_right _ pp).trans sz
    specialize ih h
    rw [crossRows]
    simp only [cross_eq,List.length_cons,crossTime,Nat.succ_mul] at *
    refine (Nat.add_le_add_right (Nat.add_le_add ih ((pair_le _ _ _ 1
      (by intros;exact le_rfl)).trans (pair_mono l h le_rfl))) 1).trans ?_
    omega

abbrev Source (n : ℕ) := (v : ℕ) → List (Fin n → Fin (v+1))
def support (L : Source n) : Maps n := fun i => (L i).toFinset

def panel (L : Source n) (j : ℕ) :=
  (L j).attach.map fun x => (⟨x.val,List.mem_toFinset.mpr x.property⟩ : ↥(support L j))

theorem panel_all (L : Source n) (j : ℕ) (u : ↥(support L j)) : u ∈ panel L j := by
  let i := List.mem_toFinset.mp (show u.val ∈ (L j).toFinset from u.property)
  exact List.mem_map.mpr ⟨⟨u,i⟩,List.mem_attach _ _,rfl⟩

def supply (L : Source n) (v : Profile k b) :=
  let t := crossRows (fun i => panel L (v.val i).val) (List.finRange (k/b+1))
  let a := collect (fun z => Job.mk (show Choices (support L) v from
    fun i => z i (List.mem_finRange i)) 1) t.out
  Job.mk a.out (a.cost+t.cost)

theorem supply_all (L : Source n) (v : Profile k b) (x : Choices (support L) v) :
    x ∈ (supply L v).out := by
  simp only [supply,collect_eq,cross_eq]
  exact List.mem_map.mpr ⟨fun i _ => x i,
    (List.mem_pi _ _).mpr (fun i _ => panel_all _ _ _),rfl⟩

def supplyTime (k b : ℕ) :=
  loop (2^(48*k)) 1 + crossTime (k/b+1) (2^(48*k))

theorem supply_ok (L : Source n) (v : Profile k b)
    (bounds : ∀ j, 0 < (L j).length ∧ (L j).length ≤ 2^(48*j)) :
    (supply L v).out.length ≤ 2^(48*k) ∧ (supply L v).cost ≤ supplyTime k b := by
  let vs := fun i => panel L (v.val i).val
  let is := List.finRange (k/b+1)
  have length (i) : (vs i).length = (L (v.val i).val).length := by simp [vs,panel]
  have cap : (is.pi vs).length ≤ 2^(48*k) := by
    rw [cross_len,← List.prod_toFinset _ (List.nodup_finRange _)]
    have E : is.toFinset = Finset.univ := by ext; simp [is]
    rw [E]
    apply le_trans (b := ∏ i, (2:ℕ)^(48*(v.val i).val))
    · exact Finset.prod_le_prod' fun i _ => (length i).le.trans (bounds _).2
    rw [Finset.prod_pow_eq_pow_sum,← Finset.mul_sum]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ v.property)
  have H := cross_le vs is _ (fun i => (bounds _).1.trans_le (length i).ge) cap
  rw [show is.length = _ from List.length_finRange] at H
  simp only [supply,collect_eq,List.length_map,cross_eq]
  exact ⟨cap,Nat.add_le_add ((collect_le _ _ 1 (by intros;exact le_rfl)).trans
    (loop_le cap le_rfl)) H⟩

end Hazard.Build.Costed.ScheduleRows
