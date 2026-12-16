import ScanOutput
import TreeClock

/-! Eager Toeplitz products and bitwise search for the position of
an output word. Each bit read starts at the head of its list. -/
namespace Hazard.Build.Costed.Seeds
open Tables BinaryField BinaryField.Scan Hash
variable {a b m w u : ℕ}

def bitAt (x : Bits a) (i : Fin a) := read (List.ofFn x) i.val

theorem bit_ok (x : Bits a) (i : Fin a) :
    (bitAt x i).out = x i ∧ (bitAt x i).cost ≤ a+1 := by
  obtain ⟨eq,h⟩ := read_spec (List.ofFn x) i.val
  rw [List.getElem?_ofFn,dif_pos i.isLt] at eq
  rw [List.length_ofFn] at h
  exact ⟨eq,h⟩

def entry (s : Bits (a+b)) (x : Bits (a+1)) (i : Fin b) (j : Fin (a+1)) :=
  two (· * ·) (bitAt s (diagonal i j)) (bitAt x j)

def output (s : Bits (a+b)) (x : Bits (a+1)) (i : Fin b) :=
  Scan.visit (· + ·) 0 (entry s x i) (List.finRange (a+1))

theorem sum_visit {A : Type} (f : A → Job Bit) (xs : List A) :
    (Scan.visit (· + ·) 0 f xs).out = (xs.map (fun x => (f x).out)).sum := by
  induction xs <;> simp [Scan.visit, *]

theorem output_eq (s : Bits (a+b)) (x : Bits (a+1)) (i : Fin b) :
    (output s x i).out = toeplitz s x i := by
  simp only [output,sum_visit,entry,two,fun v j => (bit_ok v j).1,toeplitz]
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  simp

def product (s : Bits (a+b)) (x : Bits (a+1)) :=
  let v := fill (List.finRange b) (output s x)
  Job.mk (fun i => (look 0 i v.out).out) v.cost

def dotTime (u : ℕ) := loop (u+1) ((u+1)+(u+1+1)+1)
def productTime (u : ℕ) := loop u (dotTime u+1)

theorem product_ok (s : Bits (a+b)) (x : Bits (a+1)) (cap : a+b ≤ u) :
    (product s x).out = toeplitz s x ∧ (product s x).cost ≤ productTime u := by
  have H (i : Fin b) : (output s x i).cost ≤ dotTime u := by
    refine (Scan.visit_le _ _ _ _ _ ?_).trans
      (loop_le (List.length_finRange.le.trans (Nat.succ_le_succ (by omega : a ≤ u))) le_rfl)
    intro j _
    exact Nat.add_le_add_right (Nat.add_le_add
      ((bit_ok _ _).2.trans (Nat.succ_le_succ cap)) ((bit_ok _ _).2.trans (by omega))) 1
  exact ⟨funext (fun i => (fill_eq _ _ _ i (List.mem_finRange i)).trans (output_eq s x i)),
    (fill_spec _ _ _ H).2.trans (loop_le (List.length_finRange.le.trans (by omega : b ≤ u)) le_rfl)⟩

def same (v w : Bits b) :=
  every (fun i => two (fun x y => decide (x = y)) (bitAt v i) (bitAt w i)) (List.finRange b)

def sameTime (u : ℕ) := loop u ((u+1)+(u+1)+1)

theorem same_ok (v w : Bits b) (h : b ≤ u) :
    ((same v w).out = true ↔ v = w) ∧ (same v w).cost ≤ sameTime u := by
  constructor
  · simp only [same,every_eq,List.all_eq_true,List.mem_finRange,forall_true_left,two,
      fun x i => (bit_ok x i).1,decide_eq_true_eq]
    exact funext_iff.symm
  · refine (Scan.visit_le _ _ _ _ _ ?_).trans (loop_le (List.length_finRange.le.trans h) le_rfl)
    intro i _
    exact Nat.add_le_add_right (Nat.add_le_add
      ((bit_ok _ _).2.trans (Nat.succ_le_succ h)) ((bit_ok _ _).2.trans (Nat.succ_le_succ h))) _

def position (v : Bits b) : List (Bits b) → Job ℕ
  | [] => ⟨0,1⟩
  | w :: ws =>
    let z := same w v
    if z.out then ⟨0,z.cost+1⟩ else
      let p := position v ws
      ⟨p.out+1,z.cost+p.cost+2⟩

theorem position_ok (v : Bits b) (ws : List (Bits b)) (h : b ≤ u) :
    (position v ws).out = ws.idxOf v ∧ (position v ws).cost ≤ loop ws.length (sameTime u) := by
  induction ws with
  | nil => simp [position,loop]
  | cons w ws ih =>
    obtain ⟨eq,hc⟩ := same_ok w v h
    obtain ⟨E,L⟩ := ih
    rw [position,List.idxOf_cons]
    by_cases hw : w = v
    · rw [if_pos (eq.mpr hw)]
      constructor
      · simp [hw]
      simp only [List.length_cons,loop,Nat.succ_mul]
      omega
    · rw [if_neg (mt eq.mp hw)]
      have ne : (w == v) = false := by simp [hw]
      constructor
      · simp [ne,E,hw]
      simp only [List.length_cons,loop,Nat.succ_mul] at *
      omega

end Hazard.Build.Costed.Seeds
