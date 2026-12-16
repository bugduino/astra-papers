import Program

/-!
Structural work for the middle pass, on an ordered, shared input circuit.
We charge for both traversals of each gate list, environment lookups,
the explicit last-occurrence scan, every application of a counter closure
and a fresh scan of all literals at each call of repeatCount. A name
comparison is charged for its possible nested sum tags. These charges
model a list implementation, not instructions executed by Lean's VM.
-/
namespace Study003.Stream
open Gates Compiler Tape
open Emit (Row)
variable {n m k l : ℕ} {V : Type}

/-- Name nodes inspected in a worst-case comparison of two local labels. -/
def depth : {n m : ℕ} → Circuit n m → ℕ
  | _,_,.done => 1
  | _,_,.step _ r => 1 + depth r

theorem depth_eq (p : Circuit n m) : depth p = m-n+1 := by
  induction p with
  | done => simp [depth]
  | step g c ih =>
    have h := width_ge c
    rw [depth,ih]
    omega

/-- Two passes over the gates. The first builds the at most five rows
per gate. The second follows the output index. At depth r each
environment read or fresh name inserts or probes at most r+1 tags. -/
def gateWork : {n m : ℕ} → Circuit n m → ℕ → ℕ
  | _,_,.done,r => r+1
  | _,_,.step g p,r =>
    let uses := match g with
      | .const _ => 1
      | .neg _ => 2
      | .conj .. => 14
    2 + (uses+2)*(r+6) + gateWork p (r+1)

theorem gate_bound (p : Circuit n m) (r b : ℕ) (h : r+(m-n) ≤ b) :
    gateWork p r ≤ b + 1 + (m-n) * (2+16*(b+6)) := by
  induction p generalizing r with
  | done => simp [gateWork] at *; omega
  | @step n m g c ih =>
    have hm := width_ge c
    have h' := ih (r+1) (by omega)
    have e : m-n = (m-(n+1))+1 := by omega
    rw [e,Nat.succ_mul]
    cases g <;> rw [gateWork] <;> omega

def firstPass (p : Circuit n m) :=
  gateWork p 0 + 8*(n+1) + 10*(m-n+1)

/-- Scan counters are measured in visits and comparisons of variable
identifiers. The two maps in a row of width three see the enlarged
environment after each preceding literal. -/
def literalWork (N r : ℕ) := (N+1)*5 + r + 8

def tagWork (N r : ℕ) : Row V → ℕ
  | .one _ => literalWork N r
  | .two .. => literalWork N r + literalWork N (r+1)
  | .three .. => literalWork N r + literalWork N (r+1) + literalWork N (r+2)

def numberWork (N : ℕ) : ℕ → List (Row V) → ℕ
  | _,[] => 1
  | r,b::bs => 3 + tagWork N r b + numberWork N (r+(symbols b).length) bs

def tagLimit (N : ℕ) := 3 + 3*literalWork N (N+2)

theorem number_bound (N r : ℕ) (rs : List (Row V))
    (h : r + (rs.flatMap symbols).length ≤ N) :
    numberWork N r rs ≤ 1 + rs.length * tagLimit N := by
  induction rs generalizing r with
  | nil => simp [numberWork]
  | cons a rs ih =>
    rw [List.flatMap_cons,List.length_append] at h
    have h' := ih (r+(symbols a).length) (by omega)
    rw [numberWork,List.length_cons,Nat.succ_mul]
    cases a <;> simp only [tagWork,tagLimit,literalWork] at * <;> omega

/-- Duplicates are removed from right to left by testing for membership
in the already deduplicated tail. We charge the full scan even on a hit. -/
def distinctWork [DecidableEq V] : List V → ℕ
  | [] => 1
  | _::is => distinctWork is + is.dedup.length + 2

theorem distinct_bound [DecidableEq V] (xs : List V) :
    distinctWork xs ≤ 1 + xs.length * (xs.length + 2) := by
  induction xs with
  | nil => simp [distinctWork]
  | cons i is ih =>
    rw [distinctWork,List.length_cons]
    have h := (List.dedup_sublist is).length_le
    nlinarith

/-- For each distinct name, count its occurrences and emit its
consecutive equality rows. -/
def chainWork [DecidableEq V] (xs : List V) : List V → ℕ
  | [] => 1
  | i::is => 5*(xs.length+1) + 10*(xs.count i + 1) + chainWork xs is

theorem chain_bound [DecidableEq V] (xs is : List V) :
    chainWork xs is ≤ 1 + is.length * (15*(xs.length+1)) := by
  induction is with
  | nil => simp [chainWork]
  | cons i is ih =>
    have h : xs.count i ≤ xs.length := List.count_le_length
    rw [chainWork,List.length_cons,Nat.succ_mul is.length _]
    omega

def work [DecidableEq V] (rs : List (Row V)) :=
  let xs := rs.flatMap symbols
  10*(rs.length+1) + 5*(xs.length+1) + numberWork xs.length 0 rs +
    distinctWork xs + chainWork xs xs.dedup

def workLimit (d : ℕ) :=
  let w := 3*d
  10*(d+1) + 5*(w+1) + (1+d*tagLimit w) +
    (1+w*(w+2)) + (1+w*(15*(w+1)))

theorem work_bound [DecidableEq V] (rs : List (Row V)) (d : ℕ) (h : rs.length ≤ d) :
    work rs ≤ workLimit d := by
  let xs := rs.flatMap symbols
  have hw : xs.length ≤ 3*d := by
    refine le_trans ?_ (Nat.mul_le_mul_left 3 h)
    unfold xs
    clear h
    induction rs with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      cases b <;> simp only [symbols,List.length_cons,List.length_nil] <;> omega
  have ht := number_bound xs.length 0 rs (by simp [xs])
  have hd := distinct_bound xs
  have hc := chain_bound xs xs.dedup
  have he := (List.dedup_sublist xs).length_le.trans hw
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) ht) hd) hc).trans ?_
  unfold workLimit tagLimit literalWork
  dsimp only
  gcongr

def passLimit (d : ℕ) := d+1 + d*(2+16*(d+6)) + 8*(d+1) + 10*(d+1)

theorem pass_bound (p : Circuit n m) (d : ℕ) (h : m-n ≤ d) (hw : n ≤ d) :
    firstPass p ≤ passLimit d := by
  unfold firstPass passLimit
  have hg := gate_bound p 0 d (by omega)
  exact Nat.add_le_add (Nat.add_le_add
    (hg.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))

def middle (p : Circuit n m) (q : Circuit k l) (i : Fin m) (j : Fin l) :=
  letI := namesDec p q
  firstPass p + firstPass q + (depth p + depth q + 8) * work (inputRows p q i j)

def middleLimit (d : ℕ) := passLimit d + passLimit d + (d+10) * workLimit d

theorem middle_bound (p : Circuit n m) (q : Circuit k l) (i : Fin m) (j : Fin l)
    (d : ℕ) (h : budget n m k l ≤ d) :
    middle p q i j ≤ middleLimit d := by
  letI := namesDec p q
  have len := (system_size p q i j).1
  unfold budget at h
  have hs : (inputRows p q i j).length ≤ d := by
    rw [← erase_system,List.length_map]
    omega
  exact Nat.add_le_add (Nat.add_le_add
    (pass_bound _ _ (by omega) (by omega)) (pass_bound _ _ (by omega) (by omega)))
    (Nat.mul_le_mul (by rw [depth_eq,depth_eq]; omega) (work_bound _ _ hs))

#print axioms middle_bound

theorem middle_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun n => middleLimit (f n)) := by
  have hw := (Poly.const 3).mul h
  have hp : Poly (fun n => passLimit (f n)) := by
    exact ((((h.add (.const 1)).add (h.mul ((Poly.const 2).add
      ((Poly.const 16).mul (h.add (.const 6)))))).add
        ((Poly.const 8).mul (h.add (.const 1)))).add ((Poly.const 10).mul (h.add (.const 1))))
  have ht : Poly (fun n => tagLimit (3*f n)) :=
    (Poly.const 3).add ((Poly.const 3).mul
      ((((hw.add (.const 1)).mul (.const 5)).add (hw.add (.const 2))).add (.const 8)))
  have hd : Poly (fun n => workLimit (f n)) :=
    (((((Poly.const 10).mul (h.add (.const 1))).add ((Poly.const 5).mul (hw.add (.const 1)))).add
      ((Poly.const 1).add (h.mul ht))).add ((Poly.const 1).add (hw.mul (hw.add (.const 2))))).add
        ((Poly.const 1).add (hw.mul ((Poly.const 15).mul (hw.add (.const 1)))))
  exact (hp.add hp).add ((h.add (.const 10)).mul hd)

#print axioms middle_poly

end Study003.Stream
