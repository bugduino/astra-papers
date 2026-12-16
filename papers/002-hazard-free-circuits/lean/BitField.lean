import BitScan

/-!
Run addition, multiplication and inversion by searching the tables of
coefficient rows and candidate quotient pairs. The caller supplies the
degree. All bounds below include scans for each coefficient lookup.
-/
namespace Hazard.Build.BinaryField.Scan
variable {d : ℕ}

def pass (d : ℕ) (f : Row) (a : ℕ → Job Bit) (t : Row × Row) :=
  two (· && ·) (one (fun b => decide (b=0)) (read t.1 d))
    (every (fun i => two (fun x y => decide (x=y)) (a i.val)
      (two (· + ·) (read t.1 i.val) (mulAt f t.2 i.val))) (List.finRange (2*d+1)))

def reduce (d : ℕ) (f : Row) (a : ℕ → Job Bit) :=
  one (fun o => (o.getD (row (0:Word d),[])).1) (takeFirst (pass d f a) (pairs d))

def add (d : ℕ) (f x y : Row) := reduce d f (addAt x y)
def mul (d : ℕ) (f x y : Row) := reduce d f (mulAt x y)

def tryInv (d : ℕ) (f x y : Row) : Job Bool :=
  let z := mul d f x y
  let e := equal d z.out (row (unit d))
  let top := read y d
  ⟨decide (top.out = 0) && e.out,top.cost+z.cost+e.cost+2⟩

def inv (d : ℕ) (f x : Row) :=
  one (fun o => o.getD (row (0:Word d))) (takeFirst (tryInv d f x) (Rows d))

theorem pass_eq (f : Word d) (a : ℕ → Job Bit) (t : Word d × Word d) :
    (pass d (row f) a (pairRow t)).out = good f (fun i => (a i).out) t := by
  simp only [pass,two,one,pairRow,read_top,every_eq,good,read_eq,mul_eq]

theorem reduce_eq (f : Word d) (a : ℕ → Job Bit) :
    (reduce d (row f) a).out = row (select f (fun i => (a i).out)) := by
  simp only [reduce,one,first_eq,pairs,List.find?_map,Function.comp_def,pass_eq,select]
  cases (quotientPairs d).find? (good f (fun i => (a i).out)) <;> rfl

theorem add_eq (f x y : Word d) :
    (add d (row f) (row x) (row y)).out = row (plus f x y) := by
  rw [add,reduce_eq]
  simp only [addAt,two,read_eq,plus]

theorem times_eq (f x y : Word d) :
    (mul d (row f) (row x) (row y)).out = row (times f x y) := by
  rw [mul,reduce_eq]
  simp only [mul_eq,times]

theorem inv_eq (f x : Word d) :
    (inv d (row f) (row x)).out = row (invert f x) := by
  have H (y : Word d) : (tryInv d (row f) (row x) (row y)).out = isInverse f x y := by
    simp only [tryInv,times_eq,equal_eq,read_top,isInverse]
  simp only [inv,one,first_eq,Rows,List.find?_map,Function.comp_def,H,invert]
  cases (list d).find? (isInverse f x) <;> rfl

def perBit (d : ℕ) := 2*(d+2)+1 + conv d
def passTime (d : ℕ) := (d+2+1) + loop (2*d+1) (perBit d+(d+2+conv d+1)+1) + 1
def redTime (d : ℕ) := loop (count d*count d) (passTime d) + 1
def invTime (d : ℕ) := loop (count d) (d+2+redTime d+loop (d+1) (2*(d+2)+1)+2)+1

theorem pass_le (f : Word d) (a : ℕ → Job Bit) (ha : ∀ i ≤ 2*d, (a i).cost ≤ perBit d)
    (r q : Word d) : (pass d (row f) a (row r,row q)).cost ≤ passTime d := by
  refine Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (read_le r d)) ?_)
  refine (visit_le _ _ _ _ (perBit d+(d+2+conv d+1)+1) ?_).trans ?_
  · intro i _
    have hi : i.val ≤ 2*d := Nat.le_of_lt_succ i.isLt
    exact Nat.succ_le_succ (Nat.add_le_add (ha _ hi) (Nat.succ_le_succ
      (Nat.add_le_add (read_le r _) (mul_le f q _ hi))))
  · rw [List.length_finRange]

theorem reduce_le (f : Word d) (a : ℕ → Job Bit) (ha : ∀ i ≤ 2*d, (a i).cost ≤ perBit d) :
    (reduce d (row f) a).cost ≤ redTime d := by
  refine Nat.succ_le_succ ((first_le _ _ (passTime d) ?_).trans ?_)
  · intro t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    exact pass_le _ _ ha p.1 p.2
  · rw [pairs_len]

theorem add_bound (f x y : Word d) :
    (add d (row f) (row x) (row y)).cost ≤ redTime d := by
  apply reduce_le
  intro i _
  exact (Nat.succ_le_succ (Nat.add_le_add (read_le x i) (read_le y i))).trans
    (by unfold perBit; rw [two_mul]; exact Nat.le_add_right _ _)

theorem times_bound (f x y : Word d) :
    (mul d (row f) (row x) (row y)).cost ≤ redTime d :=
  reduce_le _ _ fun i hi => (mul_le x y i hi).trans (Nat.le_add_left _ _)

theorem inv_bound (f x : Word d) :
    (inv d (row f) (row x)).cost ≤ invTime d := by
  refine Nat.succ_le_succ ((first_le _ _ (d+2+redTime d+loop (d+1) (2*(d+2)+1)+2) ?_).trans ?_)
  · intro t ht
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
    simp only [tryInv,times_eq]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (read_le _ _) (times_bound _ _ _)) (equal_le _ _)) 2
  · rw [rows_len]

#print axioms add_bound
#print axioms times_bound
#print axioms inv_bound

end Hazard.Build.BinaryField.Scan
