import ScanNames

/-! Eagerly build the names of all n inputs, including unused inputs.
The exponent-vector table is shared among all names. -/
namespace Hazard.Build.Costed.Rates
open Fast Recolor BinaryField.Scan Resolver Direct.Flat.Format Compare Packing
variable {n b r : ℕ}

def makeName (vs : List (Fin r → Fin (b+1))) (i : Fin n) :=
  let v := chosen (2^b) i.val
  let a := collect (entry vs) v.out
  Job.mk a.out (a.cost+v.cost)

def oneName (n b r : ℕ) := loop (2^b) ((b+1)^r+1+expandTime b r) +
  (loop (2^b) (2^b+1)+digitCost (2^b) n)

theorem name_ok (h : 2^b ≤ (b+1)^r) (i : Fin n) :
    (makeName (Naming.vectors b r) i).out = sourceTerms h i ∧
    (makeName (Naming.vectors b r) i).cost ≤ oneName n b r := by
  obtain ⟨eq,hv⟩ := chosen_ok (2^b) i.val
  have H := Nat.add_le_add_right
    (Nat.mul_le_mul_left (2^b) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 i.isLt.le) 2)) 1
  simp only [makeName,eq,collect_eq,fun j => (entry_ok h j).1,distinct_terms h]
  refine ⟨trivial,Nat.add_le_add ((Costed.collect_le _ _ _ (fun j _ => (entry_ok h j).2)).trans
    (loop_le ((List.length_filter_le _ _).trans List.length_finRange.le) le_rfl))
    (hv.trans (Nat.add_le_add_left H _))⟩

def book (n b r : ℕ) :=
  let xs := vectors (List.finRange (b+1)) 0 (List.finRange r)
  let a := fill (List.finRange n) (makeName xs.out)
  Job.mk (fun i => (look [] i a.out).out) (xs.cost+a.cost)

def priceBook (n b r : ℕ) :=
  vecTime r (b+1) ((b+1)^r) + loop n (oneName n b r+1)

theorem book_ok (h : 2^b ≤ (b+1)^r) (n : ℕ) :
    (book n b r).out = sourceTerms h ∧ (book n b r).cost ≤ priceBook n b r := by
  have hv := vectors_le (List.finRange (b+1)) 0 (List.finRange r) r (b+1) ((b+1)^r)
    List.length_finRange.le List.length_finRange.le (Nat.succ_pos _) le_rfl
  have H := fill_spec (List.finRange n) (makeName (Naming.vectors b r)) (oneName n b r)
    (fun i => (name_ok h i).2)
  simp only [book,vectors_eq]
  refine ⟨funext (fun i => ?_),Nat.add_le_add hv
    (H.2.trans (loop_le List.length_finRange.le le_rfl))⟩
  exact (fill_eq _ _ [] i (List.mem_finRange i)).trans (name_ok h i).1

theorem width_pos (n : ℕ) : 1 ≤ Packing.width n := Nat.succ_pos _

theorem book_small : Small (fun x =>
    priceBook x.n (Packing.width x.n+1) (Naming.radix (Packing.width x.n+1))) := by
  have one := number 1
  have two := number 2
  have s := width_small
  have f : Small (fun x => Naming.radix (Packing.width x.n+1)) :=
    dominated s (fun _ => (Naming.radix_spec (Nat.succ_pos _)).1)
  have l : Small (fun x => 2^(Packing.width x.n+1)) := by
    simpa only [one_mul] using width_exp 1
  have v : Small (fun x => (Packing.width x.n+1+1)^Naming.radix (Packing.width x.n+1)) :=
    dominated (width_exp 2) fun _ => (Naming.radix_spec (Nat.succ_pos _)).2.2
  have exp := one.add (f.times ((loop_small (f.times s) one).add ((two.times s).add two)))
  have send := (l.times ((two.times smallN).add two)).add one
  have nm := (loop_small l ((v.add one).add exp)).add ((loop_small l (l.add one)).add send)
  exact (vec_small f (s.add one) v).add (loop_small smallN (nm.add one))

end Hazard.Build.Costed.Rates
