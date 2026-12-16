import Pipeline

/-!
Structural equality of two numbered DAGs. A lookup never descends into
a syntax tree. Row i of the dynamic program stores the comparison of
node i on the left with every node on the right, in address order.
-/
namespace Hazard.Build.Compare
open Emit
variable {I : Type} [DecidableEq I]

abbrev Matrix := List (List Bool)

def cell (m : Matrix) (i j : ℕ) := ((m[i]?).getD [])[j]?.getD false

def pair (r : ℕ → ℕ → Bool) : Op I → Op I → Bool
  | .con a, .con b => decide (a = b)
  | .inp i, .inp j => decide (i = j)
  | .neg i, .neg j => r i j
  | .gate a i k, .gate b j l => decide (a = b) && r i j && r k l
  | _, _ => false

def scan (m : Matrix) (a : Op I) : ℕ → List (Op I) → List Bool
  | _, [] => []
  | k, b::bs => pair (fun i j => cell m i (k+1+j)) a b :: scan m a (k+1) bs

def table : List (Op I) → List (Op I) → Matrix
  | [],_ => []
  | a::as,bs =>
    let m := table as bs
    scan m a 0 bs :: m

def atPos (xs : List (Op I)) (i : ℕ) := nodeAt (graph xs) i

omit [DecidableEq I] in
theorem head (a : Op I) (xs : List (Op I)) :
    atPos (a :: xs) 0 = buildOp (graph xs) a := by rfl

omit [DecidableEq I] in
theorem tail (a : Op I) (xs : List (Op I)) (i : ℕ) :
    atPos (a :: xs) (i+1) = atPos xs i := by
  simp [atPos,graph,nodeAt]

theorem pair_spec (as bs : List (Op I)) (a b : Op I) (r : ℕ → ℕ → Bool)
    (h : ∀ i j, i < as.length → j < bs.length →
      (r i j = true ↔ atPos as i = atPos bs j))
    (ha : a.readyAt as.length) (hb : b.readyAt bs.length) :
    pair r a b = true ↔ buildOp (graph as) a = buildOp (graph bs) b := by
  cases a <;> cases b <;>
    simp only [pair,Op.readyAt,buildOp,Bool.and_eq_true,decide_eq_true_eq,
      Circuit.con.injEq,Circuit.inp.injEq,Circuit.neg.injEq,Circuit.gate.injEq,
      Bool.false_eq_true,reduceCtorEq] at *
  · exact h _ _ ha hb
  · rw [h _ _ ha.1 hb.1,h _ _ ha.2 hb.2,and_assoc]
    rfl

theorem scan_spec (m : Matrix) (as bs : List (Op I)) (a : Op I)
    (k : ℕ) (h : ∀ i j, i < as.length → j < bs.length →
      (cell m i (k+j) = true ↔ atPos as i = atPos bs j))
    (ha : a.readyAt as.length) (hb : valid bs) (r : ℕ) (hr : r < bs.length) :
    (scan m a k bs)[r]?.getD false = true ↔ buildOp (graph as) a = atPos bs r := by
  induction bs generalizing k r with
  | nil => simp at hr
  | cons b bs ih =>
    have h' (i j) (hi : i < as.length) (hj : j < bs.length) :
        cell m i (k+1+j) = true ↔ atPos as i = atPos bs j := by
      rw [show k+1+j = k+(j+1) by omega,h i (j+1) hi (by simp [hj]),tail]
    cases r with
    | zero =>
      rw [scan,head]
      exact pair_spec as bs a b _ h' ha hb.1
    | succ r =>
      rw [scan,tail,List.getElem?_cons_succ]
      exact ih _ h' hb.2 r (by simpa using hr)

theorem table_spec (as bs : List (Op I)) (ha : valid as) (hb : valid bs)
    (i j : ℕ) (hi : i < as.length) (hj : j < bs.length) :
    cell (table as bs) i j = true ↔ atPos as i = atPos bs j := by
  induction as generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      rw [table,head]
      apply scan_spec _ as bs a 0 _ ha.1 hb j hj
      intro i j h g
      rw [Nat.zero_add]
      exact ih ha.2 i j h g
    | succ i =>
      rw [table,tail]
      simp only [cell,List.getElem?_cons_succ]
      exact ih ha.2 i j (by simpa using hi) hj

#print axioms table_spec

/-- List access cost in visited cells. An out-of-range lookup
also visits the final empty list. -/
def fetch {A : Type} : List A → ℕ → Option A × ℕ
  | [],_ => (none,1)
  | a::_,0 => (some a,1)
  | _::xs,n+1 =>
    let z := fetch xs n
    (z.1,z.2+1)

theorem fetch_ok {A : Type} (xs : List A) (i : ℕ) :
    (fetch xs i).1 = xs[i]? ∧ (fetch xs i).2 ≤ xs.length+1 := by
  induction xs generalizing i with
  | nil => simp [fetch]
  | cons a xs ih =>
    cases i with
    | zero => simp [fetch]
    | succ i =>
      simpa only [fetch,List.length_cons,List.getElem?_cons_succ,Nat.add_le_add_iff_right]
        using ih i

def probe (m : Matrix) (i j : ℕ) : Bool × ℕ :=
  let u := fetch m i
  let v := fetch (u.1.getD []) j
  (v.1.getD false,u.2+v.2)

theorem probe_ok (m : Matrix) (i j w : ℕ) (h : ∀ r ∈ m, r.length ≤ w) :
    (probe m i j).1 = cell m i j ∧ (probe m i j).2 ≤ m.length+w+2 := by
  have ha := fetch_ok m i
  have hb := fetch_ok (m[i]?.getD []) j
  have hw : (m[i]?.getD []).length ≤ w := by
    cases e : m[i]? with
    | none => exact Nat.zero_le _
    | some a => exact h a (List.mem_of_getElem? e)
  unfold probe cell
  simp only [ha.1,hb.1,true_and]
  omega

/-- Count a fixed charge for decoding a pair of instructions and
one visit for every list cell inspected while reading predecessor data. -/
def test (r : ℕ → ℕ → Bool × ℕ) : Op I → Op I → Bool × ℕ
  | .con a, .con b => (decide (a=b),8)
  | .inp i, .inp j => (decide (i=j),8)
  | .neg i, .neg j =>
    let x := r i j
    (x.1,x.2+8)
  | .gate a i k, .gate b j l =>
    let x := r i j
    let y := r k l
    (decide (a=b) && x.1 && y.1, x.2+y.2+8)
  | _,_ => (false,8)

theorem test_ok (m : Matrix) (k w : ℕ) (h : ∀ r ∈ m, r.length ≤ w) (a b : Op I) :
    let z := test (fun i j => probe m i (k+1+j)) a b
    z.1 = pair (fun i j => cell m i (k+1+j)) a b ∧ z.2 ≤ 2*(m.length+w+2)+8 := by
  have he (i j) := (probe_ok m i (k+1+j) w h).1
  have hb (i j) := (probe_ok m i (k+1+j) w h).2
  cases a <;> cases b <;> simp only [test,pair,he,true_and]
  all_goals first | omega | exact (Nat.add_le_add_right ((hb _ _).trans (by omega)) _) |
    exact Nat.add_le_add_right ((Nat.add_le_add (hb _ _) (hb _ _)).trans (by omega)) _

def pass (m : Matrix) (a : Op I) : ℕ → List (Op I) → List Bool × ℕ
  | _,[] => ([],1)
  | k,b::bs =>
    let h := test (fun i j => probe m i (k+1+j)) a b
    let t := pass m a (k+1) bs
    (h.1 :: t.1,h.2+t.2+1)

theorem pass_ok (m : Matrix) (a : Op I) (k w : ℕ) (h : ∀ r ∈ m, r.length ≤ w)
    (bs : List (Op I)) :
    (pass m a k bs).1 = scan m a k bs ∧
    (pass m a k bs).2 ≤ 1 + bs.length * (2*(m.length+w+2)+9) := by
  induction bs generalizing k with
  | nil => simp [pass,scan]
  | cons b bs ih =>
    obtain ⟨e,g⟩ := test_ok m k w h a b
    obtain ⟨u,v⟩ := ih (k+1)
    rw [pass,scan,List.length_cons,Nat.succ_mul]
    exact ⟨congrArg₂ List.cons e u,by dsimp only; omega⟩

theorem rectangular (as bs : List (Op I)) :
    (table as bs).length = as.length ∧ ∀ r ∈ table as bs, r.length ≤ bs.length := by
  have length (m : Matrix) (a : Op I) (k : ℕ) (l : List (Op I)) :
      (scan m a k l).length = l.length := by
    induction l generalizing k with
    | nil => rfl
    | cons b l ih => simp [scan,ih]
  induction as with
  | nil => simp [table]
  | cons a as ih =>
    rw [table,List.length_cons,List.length_cons,List.forall_mem_cons]
    exact ⟨congrArg Nat.succ ih.1,(length ..).le,ih.2⟩

def compute : List (Op I) → List (Op I) → Matrix × ℕ
  | [],_ => ([],1)
  | a::as,bs =>
    let t := compute as bs
    let r := pass t.1 a 0 bs
    (r.1::t.1,t.2+r.2+1)

def bound (n m : ℕ) := 1 + n*(2 + m*(2*(n+m+2)+9))

theorem compute_ok (as bs : List (Op I)) :
    (compute as bs).1 = table as bs ∧ (compute as bs).2 ≤ bound as.length bs.length := by
  induction as with
  | nil => simp [compute,table,bound]
  | cons a as ih =>
    obtain ⟨e,h⟩ := rectangular as bs
    obtain ⟨u,v⟩ := pass_ok _ a 0 _ h bs
    rw [e] at v
    rw [compute,table]
    simp only [ih.1,u,true_and,List.length_cons]
    have aux := Nat.add_le_add_right (Nat.add_le_add ih.2 v) 1
    apply aux.trans
    unfold bound
    rw [Nat.succ_mul]
    nlinarith

/-- Compute all equalities on the two heaps. The returned data and
the charge come from the same execution, including the case of two
pointers to one previous wire. -/
theorem addresses (as bs : List (Op I)) (ha : valid as) (hb : valid bs) :
    let m := compute as bs
    m.2 ≤ bound as.length bs.length ∧
    ∀ i j, i < as.length → j < bs.length →
      (cell m.1 i j = true ↔ atPos as i = atPos bs j) := by
  obtain ⟨e,h⟩ := compute_ok as bs
  exact ⟨h,by rw [e]; exact table_spec _ _ ha hb⟩

/-- Gate i points twice to its predecessor. The tree it denotes has
exponentially many leaves. -/
def doubled (x : I) : ℕ → List (Op I)
  | 0 => [.inp x]
  | n+1 => .gate true 0 0 :: doubled x n

omit [DecidableEq I] in
theorem doubled_size (x : I) (n : ℕ) :
    (doubled x n).length = n+1 ∧ valid (doubled x n) := by
  induction n with
  | zero => exact ⟨rfl,trivial,trivial⟩
  | succ n ih =>
    rw [doubled,List.length_cons,valid,ih.1]
    exact ⟨rfl,⟨by omega,by omega⟩,ih.2⟩

#guard cell (compute (doubled 0 64) (doubled 0 64)).1 0 0
#guard !cell (compute (doubled 0 64) (doubled 1 64)).1 0 0

#print axioms compute
#print axioms addresses

end Hazard.Build.Compare
