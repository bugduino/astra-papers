import BitField

/-!
Trial factorization over binary rows. Each test includes all product
coefficients from zero through twice the target degree. The clock
includes both nonconstant tests for every candidate pair.
-/
namespace Hazard.Build.BinaryField.Scan
variable {d : ℕ}

def positiveRow (d : ℕ) (u : Row) :=
  any (fun i => two (· && ·) (one (fun a => decide (a ≠ 0)) (read u i.val))
    ⟨decide (0 < i.val),1⟩)
    (List.finRange (d+1))

def productRow (d : ℕ) (w u v : Row) :=
  every (fun i => two (fun a b => decide (a=b)) (read w i.val) (mulAt u v i.val))
    (List.finRange (2*d+1))

def unfactored (d : ℕ) (w u v : Row) :=
  one (!·) (two (· && ·) (two (· && ·) (positiveRow d u) (positiveRow d v))
    (productRow d w u v))

def check (d : ℕ) (w : Row) :=
  two (· && ·) (one (fun a => decide (a ≠ 0)) (read w d))
    (every (fun u => every (unfactored d w u) (Rows d)) (Rows d))

def choose (d : ℕ) := takeFirst (check d) (Rows d)

theorem positive_eq (x : Word d) : (positiveRow d (row x)).out = nonconstant x := by
  simp only [positiveRow,any_eq,one,two,read_eq,bit,nonconstant,dif_pos (Fin.isLt _),
    Bool.and_comm]
  congr 1
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

theorem product_eq (w u v : Word d) :
    (productRow d (row w) (row u) (row v)).out = matchesProduct w u v := by
  simp only [productRow,every_eq,two,read_eq,mul_eq,prodBit,matchesProduct]

theorem check_eq (w : Word d) : (check d (row w)).out = accepts w := by
  simp only [check,two,one,read_top,every_eq,Rows,List.all_map,Function.comp_def,
    unfactored,positive_eq,product_eq,accepts]

theorem choose_eq (d : ℕ) : (choose d).out = (search d).map row := by
  simp only [choose,first_eq,Rows,List.find?_map,Function.comp_def,check_eq,search]

def posTime (d : ℕ) := loop (d+1) (d+2+3)
def prodTime (d : ℕ) := loop (2*d+1) (d+2+conv d+1)
def testTime (d : ℕ) := posTime d+posTime d+1+prodTime d+1+1
def checkTime (d n : ℕ) := d+2+1+loop n (loop n (testTime d))+1
def searchTime (d n : ℕ) := loop n (checkTime d n)

theorem pos_bound (x : Word d) : (positiveRow d (row x)).cost ≤ posTime d := by
  refine (visit_le _ _ _ _ (d+2+3) ?_).trans ?_
  · intro i _
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (read_le x i.val)))
  · rw [List.length_finRange]; exact le_rfl

theorem product_bound (w u v : Word d) :
    (productRow d (row w) (row u) (row v)).cost ≤ prodTime d := by
  refine (visit_le _ _ _ _ (d+2+conv d+1) ?_).trans ?_
  · intro i _
    exact Nat.succ_le_succ
      (Nat.add_le_add (read_le w i.val) (mul_le u v i.val (Nat.le_of_lt_succ i.isLt)))
  · rw [List.length_finRange]; exact le_rfl

theorem test_bound (w u v : Word d) :
    (unfactored d (row w) (row u) (row v)).cost ≤ testTime d :=
  Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add
    (Nat.succ_le_succ (Nat.add_le_add (pos_bound u) (pos_bound v))) (product_bound w u v)))

theorem check_bound (w : Word d) : (check d (row w)).cost ≤ checkTime d (count d) := by
  refine Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (read_le w d)) ?_)
  refine (visit_le _ _ _ _ (loop (count d) (testTime d)) ?_).trans ?_
  · intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    refine (visit_le _ _ _ _ (testTime d) ?_).trans ?_
    · intro b hb
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact test_bound w u v
    · rw [rows_len]
  · rw [rows_len]

theorem search_bound (d : ℕ) : (choose d).cost ≤ searchTime d (count d) := by
  refine (first_le _ _ (checkTime d (count d)) ?_).trans ?_
  · intro t ht
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
    exact check_bound w
  · rw [rows_len]; exact le_rfl

#print axioms choose_eq
#print axioms search_bound

end Hazard.Build.BinaryField.Scan
