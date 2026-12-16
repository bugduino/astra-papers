import OrderCost

/-! A choice is ordered by its complete table of values. The first
coordinate of the table is a group and the second an input position. -/
namespace Hazard.Build.Costed.ScheduleRows
open Fast Public Packing Tables BinaryField.Scan
variable {n k b a d : ℕ}

def lineCap (n k : ℕ) := loop n (k+1+(k+1))

theorem line_le {xs ys : List ℕ}
    (l : xs.length ≤ n) (p : ∀ i ∈ xs, i ≤ k) (q : ∀ i ∈ ys, i ≤ k) :
    (before below xs ys).cost ≤ lineCap n k := by
  refine (before_le _ _ _ ?_).trans (loop_le l le_rfl)
  intro x hx y hy
  exact ⟨(below_spec x y).2.trans (Nat.succ_le_succ (p x hx)),
    (below_spec y x).2.trans (Nat.succ_le_succ (q y hy))⟩

theorem choice_shape (H : Maps n) (v : Profile k b) (c : Choices H v) :
    (choiceKey H v c).length = k/b+1 ∧
    ∀ r ∈ choiceKey H v c, r.length ≤ n ∧ ∀ x ∈ r, x ≤ k := by
  refine ⟨by simp [choiceKey],?_⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  refine ⟨by simp,?_⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact (Nat.le_of_lt_succ ((c i).val j).isLt).trans (Nat.le_of_lt_succ (v.val i).isLt)

def choiceCap (n k b : ℕ) := loop (k/b+1) (lineCap n k + lineCap n k)

theorem choice_le (H : Maps n) (v : Profile k b) (x y : Choices H v) :
    (before (before below) (choiceKey H v x) (choiceKey H v y)).cost ≤ choiceCap n k b := by
  obtain ⟨l,p⟩ := choice_shape H v x
  have q := (choice_shape H v y).2
  refine (before_le _ _ _ ?_).trans (loop_le l.le le_rfl)
  intro i hi j hj
  exact ⟨line_le (p i hi).1 (p i hi).2 (q j hj).2,
    line_le (q j hj).1 (q j hj).2 (p i hi).2⟩

def sortedChoices (L : Source n) (v : Profile k b) :=
  let a := supply L v
  let s := measuredOrder (choiceKey (support L) v) (before (before below)) a.out
  Job.mk s.out (a.cost+s.cost)

def comparisons (d a : ℕ) := loop d (loop d (a+a))

def sortedTime (n k b : ℕ) :=
  supplyTime k b + comparisons (2^(48*k)) (choiceCap n k b)

theorem sorted_choices (L : Source n) (v : Profile k b)
    (bounds : ∀ j, 0 < (L j).length ∧ (L j).length ≤ 2^(48*j)) :
    (sortedChoices L v).out = (listChoices (support L) v).val ∧
    (sortedChoices L v).cost ≤ sortedTime n k b := by
  obtain ⟨l,c⟩ := supply_ok L v bounds
  have e := before_ok (fun x y => (below_spec x y).1)
  have H := measured_ok (choiceKey (support L) v) (key_inj _ _) _ (before_ok e)
    (choice_le _ v) _ (supply_all L v) l
  exact ⟨H.1,Nat.add_le_add c H.2⟩

theorem comparisons_small {f g : Input → ℕ} (a : Small f) (z : Small g) :
    Small (fun x => comparisons (f x) (g x)) :=
  loop_small a (loop_small a (z.add z))

theorem sorted_small : Small (fun x => sortedTime x.n x.k (Packing.width x.n)) := by
  have g : Small (fun x => x.k/Packing.width x.n + 1) :=
    dominated (smallK.add (number 1)) (fun _ => Nat.succ_le_succ (Nat.div_le_self _ _))
  have s : Small (fun x => 2^(48*x.k)) := by
    refine dominated (twoK.power 48) fun x => ?_
    rw [← pow_mul,mul_comm 48]
  have supply : Small (fun x => supplyTime x.k (Packing.width x.n)) :=
    dominated choices_small fun _ => Nat.le_add_right _ _
  have K := smallK.add (number 1)
  have row := loop_small smallN (K.add K)
  exact supply.add (comparisons_small s (loop_small g (row.add row)))

end Hazard.Build.Costed.ScheduleRows
