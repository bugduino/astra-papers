import FieldAllowance

/-! Materialize every field element, in the order used by the hash
and color tables. Remove earlier duplicate zeroes by bit comparisons. -/
namespace Hazard.Build.Costed.Listing
open BinaryField BinaryField.Scan Packing
variable {m : Modulus} {u : ℕ}

def makeElem (m : Modulus) (w : BinaryField.Word m.d) : Job (Elem m) :=
  let v := read (row w) m.d
  let x : Elem m := if h : v.out = 0 then ⟨w,(low w m.hd).mp ((read_top w).symm.trans h)⟩ else 0
  ⟨x,v.cost+2⟩

theorem make_ok (m : Modulus) (w : BinaryField.Word m.d) :
    (makeElem m w).out = Elem.wrap m w ∧ (makeElem m w).cost ≤ m.d+2+2 := by
  refine ⟨?_,Nat.add_le_add_right (read_le w m.d) _⟩
  simp only [makeElem,Elem.wrap,read_top]

def present (x : Elem m) (xs : List (Elem m)) :=
  Scan.any (fun y => equal m.d (row x.raw) (row y.raw)) xs

theorem present_ok (x : Elem m) (xs : List (Elem m)) :
    (present x xs).out = true ↔ x ∈ xs := by
  have E (y : Elem m) : x.raw = y.raw ↔ y = x := by
    cases x; cases y; simp [eq_comm]
  simp only [present,any_eq,List.any_eq_true,equal_eq,decide_eq_true_iff,E,exists_eq_right]

def uniqueRows : List (Elem m) → Job (List (Elem m))
  | [] => ⟨[],1⟩
  | x :: xs =>
    let v := present x xs
    let r := uniqueRows xs
    ⟨if v.out then r.out else x :: r.out,r.cost+v.cost+3⟩

theorem unique_ok (xs : List (Elem m)) :
    (uniqueRows xs).out = xs.dedup := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [uniqueRows,present_ok,ih]
    by_cases h : x ∈ xs
    · rw [if_pos h,List.dedup_cons_of_mem h]
    · rw [if_neg h,List.dedup_cons_of_not_mem h]

def compareTime (u : ℕ) := loop (u+1) (2*(u+2)+1)
theorem unique_le (xs : List (Elem m)) (hd : m.d ≤ u) (len : xs.length ≤ u) :
    (uniqueRows xs).cost ≤ loop xs.length (loop u (compareTime u)) := by
  induction xs with
  | nil => simp [uniqueRows,loop]
  | cons x xs ih =>
    rw [List.length_cons] at len
    specialize ih (by omega)
    have h : (present x xs).cost ≤ loop u (compareTime u) := by
      refine (visit_le _ _ _ _ _ ?_).trans (loop_le (by omega : xs.length ≤ u) le_rfl)
      intro y _
      exact (equal_le x.raw y.raw).trans (loop_le (Nat.succ_le_succ hd)
        (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hd 2))))
    rw [uniqueRows,List.length_cons,loop,Nat.succ_mul]
    unfold loop at ih
    simp only [loop] at *
    omega

def build (m : Modulus) :=
  let v := vectors ([0,1] : List Bit) 0 (List.finRange (m.d+1))
  let a := collect (makeElem m) v.out
  let r := uniqueRows a.out
  Job.mk r.out (v.cost+a.cost+r.cost)

theorem build_eq (m : Modulus) : (build m).out = Elem.entries m := by
  simp only [build,unique_ok,collect_eq,fun w => (make_ok m w).1,vectors_eq]
  rfl

def time (u : ℕ) :=
  vecTime u 2 u + loop u (u+2+2) + loop u (loop u (compareTime u))

theorem build_le (hd : m.d+1 ≤ u) (hn : count m.d ≤ u) :
    (build m).cost ≤ time u := by
  let v := vectors ([0,1] : List Bit) 0 (List.finRange (m.d+1))
  have small : v.out.length ≤ u := by
    rw [show v.out = list m.d from vectors_eq ..,BinaryField.length]
    exact hn
  have H := vectors_le ([0,1] : List Bit) 0 (List.finRange (m.d+1))
    (m.d+1) 2 u List.length_finRange.le le_rfl (by decide) hn
  have l : (collect (makeElem m) v.out).out.length ≤ u := by
    rw [collect_eq,List.length_map]
    exact small
  have d : m.d ≤ u := by omega
  refine Nat.add_le_add (Nat.add_le_add (H.trans ?_) ?_) ?_
  · unfold vecTime
    gcongr
  · exact (collect_le _ _ _ (fun x _ => (make_ok m x).2)).trans
      (loop_le small (Nat.add_le_add_right (Nat.add_le_add_right d 2) 2))
  · exact (unique_le _ d l).trans (loop_le l le_rfl)

theorem time_small {f : Input → ℕ} (a : Small f) :
    Small (fun x => time (f x)) := by
  have one := number 1
  have two := number 2
  have pair := (loop_small (two.times a) two).add (loop_small two (loop_small a (number 3)))
  have v := (a.times (pair.add two)).add two
  have e := loop_small (a.add one) ((two.times (a.add two)).add one)
  exact (v.add (loop_small a ((a.add two).add two))).add (loop_small a (loop_small a e))

theorem build_all (m : Modulus) (x : Elem m) : x ∈ (build m).out := by
  rw [build_eq]
  exact Elem.mem_entries x

#print axioms build_eq
#print axioms build_le

end Hazard.Build.Costed.Listing
