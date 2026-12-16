import SeedTree

/-! Scan the input index, evaluate its coefficient polynomial using
the bit interpreter and recover the label by a bitwise list search. -/
namespace Hazard.Build.Costed.First
open Fast Public Tables BinaryField BinaryField.Scan Resolver Packing
variable {n L u : ℕ} {m : Modulus}

def nameAt (t : Elem m) (i : Fin n) (L : ℕ) :=
  let v := Rates.chosen L i.val
  let e := Expr.total (fun j => Expr.power t j.val) v.out
  Job.mk (compute e) (v.cost + (e.run.cost+loop (m.d+1) (m.d+2)))

theorem name_eq (t : Elem m) (i : Fin n) (L : ℕ) :
    (nameAt t i L).out = evaluate t i L := by
  let l := (List.finRange L).filter (fun j => i.val.testBit j.val)
  have he : l.toFinset = Naming.digits n L i := by ext; simp [l,Naming.digits]
  simp only [nameAt,(Rates.chosen_ok L i.val).1,compute_eq,Expr.total_eq,
    Function.comp_def,fun j => (Expr.power_eval t j).1,evaluate]
  rw [← he,List.sum_toFinset _ ((List.nodup_finRange _).filter _)]

def maxRow (u : ℕ) := Scan.budget u u+u+2+loop (u+1) (u+2)
def polynomialTime (u : ℕ) :=
  loop u (u+1) + Direct.Flat.Format.digitCost u u + Expr.loop u (2*u+1)*maxRow u

theorem row_le (hd : m.d+1 ≤ u) (hc : count m.d ≤ u) : rowTime m.d ≤ maxRow u := by
  have h := (Nat.le_succ _).trans hd
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Scan.monotone h hc) h) _)
    (loop_le (Nat.succ_le_succ h) (Nat.add_le_add_right h _))

theorem name_le (t : Elem m) (i : Fin n) (L : ℕ)
    (hd : m.d+1 ≤ u) (hc : count m.d ≤ u) (hn : n ≤ u) (hl : L ≤ u) :
    (nameAt t i L).cost ≤ polynomialTime u := by
  let f := fun j : Fin L => Expr.power t j.val
  let v := Rates.chosen L i.val
  obtain ⟨eq,h⟩ := Rates.chosen_ok L i.val
  have len : v.out.length ≤ u := by
    unfold v
    rw [eq]
    exact (List.length_filter_le _ _).trans (List.length_finRange.le.trans hl)
  have size : (Expr.total f v.out).size ≤ Expr.loop u (2*u+1) := by
    refine (Expr.lengths f _ (2*u+1) ?_).1.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)
    intro j _
    rw [show f j = _ from rfl,(Expr.power_eval _ _).2]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (j.isLt.le.trans hl))
  refine Nat.add_le_add (h.trans (Nat.add_le_add
    (loop_le hl (Nat.succ_le_succ hl)) ?_)) ((compute_cost (Expr.total f v.out)).trans
      (Nat.mul_le_mul size (row_le hd hc)))
  have ix := i.isLt.le.trans hn
  unfold Direct.Flat.Format.digitCost
  gcongr

theorem raw_rank (xs : List (Elem m)) (x : Elem m) :
    (xs.map Elem.raw).idxOf x.raw = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    by_cases h : y = x
    · simp [h]
    · have ne : y.raw ≠ x.raw := fun e => h (by cases y; cases x; simp_all)
      have a : (y.raw == x.raw) = false := by simp [ne]
      have b : (y == x) = false := by simp [h]
      rw [a,b]

def rank (xs : List (Elem m)) (all : ∀ i, i ∈ xs) (x : Elem m) :=
  let v := Seeds.position x.raw (xs.map Elem.raw)
  let d := labels xs all le_rfl
  Job.mk (if h : v.out < xs.length then (⟨v.out,h⟩ : Fin xs.length) else d x)
    (v.cost+xs.length+1)

def rankTime (u : ℕ) := loop u (Seeds.sameTime u)+u+1

theorem rank_ok (xs : List (Elem m)) (all : ∀ i, i ∈ xs) (x : Elem m)
    (hd : m.d+1 ≤ u) (len : xs.length ≤ u) :
    (rank xs all x).out = labels xs all le_rfl x ∧ (rank xs all x).cost ≤ rankTime u := by
  obtain ⟨eq,h⟩ := Seeds.position_ok x.raw (xs.map Elem.raw) hd
  rw [raw_rank] at eq
  have ok := lt_of_eq_of_lt eq (List.idxOf_lt_length_iff.mpr (all x))
  constructor
  · rw [rank,dif_pos ok]
    exact Fin.ext eq
  · exact Nat.succ_le_succ (Nat.add_le_add (h.trans
      (loop_le ((List.length_map _).le.trans len) le_rfl)) len)

theorem polynomial_small {f : Input → ℕ} (a : Small f) :
    Small (fun x => polynomialTime (f x)) := by
  have one := number 1
  have two := number 2
  have r := (((budget_small a a).add a).add two).add (loop_small (a.add one) (a.add two))
  have digit := (a.times ((two.times a).add two)).add one
  exact ((loop_small a (a.add one)).add digit).add
    ((expr_small a ((two.times a).add one)).times r)

end Hazard.Build.Costed.First
