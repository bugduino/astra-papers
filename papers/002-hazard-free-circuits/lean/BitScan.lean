import Extension

/-!
Costed scans for binary field arithmetic. Wires hold coefficient lists
in increasing degree order. Each probe starts at the head. Search visits
all entries and retains the first success. The clock counts list cells,
test dispatches, bit operations and index updates. Evaluating a probe
does not involve manipulating polynomials in a quotient field.
-/
namespace Hazard.Build.BinaryField.Scan
abbrev Row := List Bit
variable {α β : Type} {d : ℕ}

structure Job (α : Type) where
  out : α
  cost : ℕ

def one (f : α → β) (a : Job α) : Job β := ⟨f a.out,a.cost+1⟩
def two {γ : Type} (f : α → β → γ) (a : Job α) (b : Job β) : Job γ :=
  ⟨f a.out b.out,a.cost+b.cost+1⟩

def takeFirst (p : α → Job Bool) : List α → Job (Option α)
  | [] => ⟨none,1⟩
  | x::xs =>
    let a := p x
    let b := takeFirst p xs
    ⟨if a.out then some x else b.out,a.cost+b.cost+3⟩

def visit (op : α → α → α) (z : α) (f : β → Job α) : List β → Job α
  | [] => ⟨z,1⟩
  | x::xs =>
    let a := f x
    let b := visit op z f xs
    ⟨op a.out b.out,a.cost+b.cost+3⟩

def every (p : α → Job Bool) := visit (· && ·) true p
def any (p : α → Job Bool) := visit (· || ·) false p
def loop (n b : ℕ) := n*(b+3)+1

theorem first_eq (p : α → Job Bool) (xs : List α) :
    (takeFirst p xs).out = xs.find? (fun x => (p x).out) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [takeFirst,List.find?,ih]; cases (p x).out <;> rfl

theorem every_eq (p : α → Job Bool) (xs : List α) :
    (every p xs).out = xs.all (fun x => (p x).out) := by
  unfold every
  induction xs <;> simp [visit, *]

theorem any_eq (p : α → Job Bool) (xs : List α) :
    (any p xs).out = xs.any (fun x => (p x).out) := by
  unfold any
  induction xs <;> simp [visit, *]

theorem first_le (p : α → Job Bool) (xs : List α) (b : ℕ) (h : ∀ x ∈ xs, (p x).cost ≤ b) :
    (takeFirst p xs).cost ≤ loop xs.length b := by
  induction xs with
  | nil => simp [takeFirst,loop]
  | cons x xs ih =>
    specialize ih fun _ hi => h _ (List.mem_cons_of_mem _ hi)
    have := h x (List.mem_cons_self ..)
    simp only [takeFirst,List.length_cons,loop,Nat.succ_mul] at *
    omega

theorem visit_le (op : α → α → α) (z : α) (f : β → Job α) (xs : List β)
    (b : ℕ) (h : ∀ x ∈ xs, (f x).cost ≤ b) :
    (visit op z f xs).cost ≤ loop xs.length b := by
  induction xs with
  | nil => simp [visit,loop]
  | cons x xs ih =>
    specialize ih fun _ hi => h _ (List.mem_cons_of_mem _ hi)
    have := h x (List.mem_cons_self ..)
    simp only [visit,List.length_cons,loop,Nat.succ_mul] at *
    omega

def read : Row → ℕ → Job Bit
  | [],_ => ⟨0,1⟩
  | x::_,0 => ⟨x,1⟩
  | _::xs,n+1 =>
    let z := read xs n
    ⟨z.out,z.cost+1⟩

theorem read_spec (xs : Row) (i : ℕ) :
    (read xs i).out = xs[i]?.getD 0 ∧ (read xs i).cost ≤ xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [read]
  | cons a xs ih =>
    cases i with
    | zero => simp [read]
    | succ i =>
      simp only [read,List.getElem?_cons_succ,List.length_cons]
      exact ⟨(ih i).1,Nat.succ_le_succ (ih i).2⟩

def row (x : Word d) := List.ofFn x

theorem read_eq (x : Word d) (i : ℕ) : (read (row x) i).out = bit x i := by
  rw [(read_spec _ _).1,row,List.getElem?_ofFn,bit]
  split <;> simp

theorem read_le (x : Word d) (i : ℕ) : (read (row x) i).cost ≤ d+2 := by
  simpa [row] using (read_spec (row x) i).2

def addAt (x y : Row) (i : ℕ) := two (· + ·) (read x i) (read y i)
def mulAt (x y : Row) (i : ℕ) :=
  visit (· + ·) (0:Bit) (fun j => two (· * ·) (read x j) (read y (i-j))) (List.range (i+1))

theorem sum_eq (f : ℕ → Job Bit) (n : ℕ) :
    (visit (· + ·) 0 f (List.range n)).out = ∑ i ∈ Finset.range n, (f i).out := by
  have H (s : List ℕ) :
      (visit (· + ·) 0 f s).out = (s.map (fun x => (f x).out)).sum := by
    induction s <;> simp [visit, *]
  rw [H,← List.sum_toFinset _ List.nodup_range]
  rw [show (List.range n).toFinset = Finset.range n by ext; simp]

theorem mul_eq (x y : Word d) (i : ℕ) :
    (mulAt (row x) (row y) i).out = prodBit x y i := by
  rw [mulAt,sum_eq,prodBit,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => bit x j * bit y k)]
  simp only [two,read_eq]

def conv (d : ℕ) := loop (2*d+1) (2*(d+2)+1)

theorem mul_le (x y : Word d) (i : ℕ) (h : i ≤ 2*d) :
    (mulAt (row x) (row y) i).cost ≤ conv d := by
  refine (visit_le _ _ _ _ (2*(d+2)+1) ?_).trans ?_
  · intro j _
    rw [two]
    exact Nat.succ_le_succ (by rw [two_mul]; exact Nat.add_le_add (read_le _ _) (read_le _ _))
  · rw [List.length_range]
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.succ_le_succ h))

def Rows (d : ℕ) := (list d).map row
def pairRow (p : Word d × Word d) := (row p.1,row p.2)
def pairs (d : ℕ) := (quotientPairs d).map pairRow
def count (d : ℕ) := 2^(d+1)

theorem rows_len : (Rows d).length = count d := by simp [Rows,length,count]
theorem pairs_len : (pairs d).length = count d * count d := by
  simp [pairs,quotientPairs,List.length_product,length,count]

theorem read_top (x : Word d) : (read (row x) d).out = x (Fin.last d) := by
  rw [read_eq,bit,dif_pos (Nat.lt_succ_self _)]
  rfl

def equal (d : ℕ) (x y : Row) :=
  every (fun i => two (fun a b => decide (a=b)) (read x i.val) (read y i.val))
    (List.finRange (d+1))

theorem equal_eq (x y : Word d) : (equal d (row x) (row y)).out = decide (x=y) := by
  apply Bool.eq_iff_iff.mpr
  rw [equal,every_eq,List.all_eq_true,decide_eq_true_iff,funext_iff]
  simp only [two,read_eq,bit,dif_pos (Fin.isLt _),decide_eq_true_iff,
    List.mem_finRange,forall_const]

theorem equal_le (x y : Word d) : (equal d (row x) (row y)).cost ≤ loop (d+1) (2*(d+2)+1) := by
  refine (visit_le _ _ _ _ (2*(d+2)+1) ?_).trans ?_
  · intro i _
    exact Nat.succ_le_succ ((Nat.add_le_add (read_le x i.val) (read_le y i.val)).trans
      (by rw [two_mul]))
  · rw [List.length_finRange]

#print axioms mul_eq
#print axioms mul_le

end Hazard.Build.BinaryField.Scan
