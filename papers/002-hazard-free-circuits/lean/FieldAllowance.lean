import PaidOutput

/-! A common scan allowance for field setup and every occurrence of an
expression node. Here the degree is that of the actual small field,
not an independent asymptotic parameter. -/
namespace Hazard.Build.Costed
open Packing BinaryField BinaryField.Scan Resolver

theorem budget_small {d n : Input → ℕ} (a : Small d) (b : Small n) :
    Small (fun x => Scan.budget (d x) (n x)) := by
  have one := number 1
  have two := number 2
  have three := number 3
  have dn := a.add one
  have bit := a.add two
  have length := (two.times a).add one
  have step := (two.times bit).add one
  have convolution := loop_small length step
  have probe := (bit.add convolution).add one
  have pass := ((bit.add one).add (loop_small length
    (((step.add convolution).add probe).add one))).add one
  have reduce := (loop_small (b.times b) pass).add one
  have inv := (loop_small b (((bit.add reduce).add (loop_small dn step)).add two)).add one
  have pos := loop_small dn (bit.add three)
  have test := ((((pos.add pos).add one).add (loop_small length probe)).add one).add one
  have search := loop_small b (((bit.add one).add (loop_small b (loop_small b test))).add one)
  have lines := two.times b
  have per := ((loop_small lines ((two.times dn).add one)).add lines).add two
  have table := (((((bit.add (dn.times per)).add a).add two).add b).add
    (b.times ((three.times b).add one))).add one
  exact (((table.add search).add reduce).add reduce).add inv

def orderGoal (b : ℕ) := 16*(b+1)^5
def field (b : ℕ) := Elem.modulus (orderGoal b)
def fee (b : ℕ) := rowTime (field b).d

theorem degree_small :
    Small (fun x => (field (Packing.width x.n)).d) ∧
    Small (fun x => count (field (Packing.width x.n)).d) := by
  have h := (number 16).times (width_small.power 5)
  have ok (x : Input) : 0 < orderGoal (Packing.width x.n) := by unfold orderGoal; positivity
  exact ⟨dominated ((number 2).times h) (fun x => (sizes _ (ok x)).1),
    dominated ((number 4).times h) (fun x => (sizes _ (ok x)).2)⟩

theorem fee_small : Small (fun x => fee (Packing.width x.n)) := by
  obtain ⟨d,n⟩ := degree_small
  exact (((budget_small d n).add d).add (number 2)).add
    (loop_small (d.add (number 1)) (d.add (number 2)))

def fieldSetup (b : ℕ) :=
  let d := (field b).d
  (prepare d).cost + (choose d).cost

theorem fieldSetup_le (b : ℕ) : fieldSetup b ≤ fee b := by
  let m := field b
  have H := charge m.d m.f m.f m.f
  change (prepare m.d).cost + (choose m.d).cost ≤
    Scan.budget m.d (count m.d)+m.d+2+loop (m.d+1) (m.d+2)
  omega

variable {b : ℕ}

def rowsCost (a : Expr (Elem (field b))) :=
  a.run.cost + loop ((field b).d+1) ((field b).d+2)

theorem rows_le (xs : List (Expr (Elem (field b)))) :
    (xs.map rowsCost).sum ≤ (xs.map Expr.size).sum * fee b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add (compute_cost a) ih

def arithmetic (n b : ℕ) := (1+perMenu n b)*fee b

theorem scans (n : ℕ) (xs : List (Expr (Elem (field b))))
    (h : (xs.map Expr.size).sum ≤ perMenu n b) :
    fieldSetup b + (xs.map rowsCost).sum ≤ arithmetic n b := by
  unfold arithmetic
  rw [add_mul,one_mul]
  exact Nat.add_le_add (fieldSetup_le b) ((rows_le xs).trans (Nat.mul_le_mul_right _ h))

theorem arithmetic_small : Small (fun x => arithmetic x.n (Packing.width x.n)) :=
  ((number 1).add menu_small_cost).times fee_small

#print axioms arithmetic_small

end Hazard.Build.Costed
