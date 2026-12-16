import ScanKit
import Compare

/-! Generate input names from the unary input number. Bits are read
from a little-endian list and each selected exponent vector is expanded
in full. Injectivity makes a duplicate-removal pass unnecessary. -/
namespace Hazard.Build.Costed.Rates
open Fast Recolor BinaryField.Scan Resolver Direct.Flat.Format Compare Packing
variable {n b r : ℕ}

theorem send_bit (w i n : ℕ) (hi : i < w) :
    (send w n []).1[i]? = some (n.testBit i) := by
  induction w generalizing i n with
  | zero => omega
  | succ w ih =>
    have h := (half_spec n).1
    rw [send]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Nat.testBit_zero]
      cases he : (half n).1.2 <;> rw [he] at h <;> simp at h ⊢ <;> omega
    | succ i =>
      have e : (half n).1.1 = n/2 := by
        cases he : (half n).1.2 <;> rw [he] at h <;> simp at h <;> omega
      simp only [List.getElem?_cons_succ,e,Nat.testBit_succ,ih i _ (by omega)]

def chosen (w n : ℕ) :=
  let v := send w n []
  let t (j : Fin w) :=
    let z := fetch v.1 j.val
    Job.mk (z.1.getD false) z.2
  let a := select t (List.finRange w)
  Job.mk a.out (a.cost+v.2)

theorem chosen_ok (w n : ℕ) :
    (chosen w n).out = (List.finRange w).filter (fun j => n.testBit j.val) ∧
    (chosen w n).cost ≤ loop w (w+1) + digitCost w n := by
  have E (j : Fin w) : (fetch (send w n []).1 j.val).1 = some (n.testBit j.val) :=
    (fetch_ok _ _).1.trans (send_bit _ _ _ j.isLt)
  unfold chosen
  constructor
  · simp only [select_eq,E,Option.getD_some]
  · refine Nat.add_le_add ((select_le _ _ (w+1) ?_).trans
      (loop_le List.length_finRange.le le_rfl)) (send_size _ _ _).2
    intro j _
    exact (fetch_ok _ _).2.trans (Nat.add_le_add_right (send_size w n []).1.le 1)

def expand : (r : ℕ) → (Fin r → Fin (b+1)) → Job (List (Fin r))
  | 0,_ => ⟨[],1⟩
  | r+1,v =>
    let t := expand r (fun i => v i.succ)
    let w := collect (fun i => Job.mk i.succ 1) t.out
    ⟨List.replicate (v 0).val 0 ++ w.out,t.cost + w.cost + (2*(v 0).val+2)⟩

def expandTime (b r : ℕ) := 1 + r*(loop (r*b) 1 + (2*b+2))

theorem expand_ok (r : ℕ) (v : Fin r → Fin (b+1)) :
    (expand r v).out = word r v ∧ (expand r v).cost ≤ expandTime b r := by
  induction r with
  | zero => simp [word,expand,expandTime]
  | succ r ih =>
    let u := fun i : Fin r => v i.succ
    obtain ⟨e,h⟩ := ih u
    rw [expand,word]
    simp only [← show u = (fun i => v i.succ) from rfl, e,collect_eq]
    refine ⟨trivial,?_⟩
    have H := (Costed.collect_le (fun i : Fin r => Job.mk i.succ 1) (word r u) 1
      (by intros;exact le_rfl)).trans (loop_le (word_len r u) le_rfl)
    have m : loop (r*b) 1 ≤ loop ((r+1)*b) 1 := loop_le
      (Nat.mul_le_mul_right _ (Nat.le_succ _)) le_rfl
    have L := Nat.mul_le_mul_left r (Nat.add_le_add_right m (2*b+2))
    have h0 := (v 0).isLt
    unfold expandTime at *
    rw [Nat.succ_mul r (loop _ _ + _)]
    omega

def entry (vs : List (Fin r → Fin (b+1))) (j : Fin (2^b)) :=
  let v := fetch vs j.val
  let t := expand r (v.1.getD (fun _ => 0))
  Job.mk t.out (v.2+t.cost)

theorem entry_ok (h : 2^b ≤ (b+1)^r) (j : Fin (2^b)) :
    (entry (Naming.vectors b r) j).out = word r (Naming.symbols h j) ∧
    (entry (Naming.vectors b r) j).cost ≤ (b+1)^r+1+expandTime b r := by
  let vs := Naming.vectors b r
  have E : (fetch vs j.val).1 = some (Naming.symbols h j) := by
    rw [(fetch_ok _ _).1,List.getElem?_eq_getElem
      (show j.val < vs.length by rw [show vs.length = _ from Naming.vec_size b r];exact j.isLt.trans_le h)]
    rfl
  have L := (fetch_ok vs j.val).2.trans (Nat.add_le_add_right (Naming.vec_size b r).le 1)
  simp only [entry,← show vs = Naming.vectors b r from rfl,E,Option.getD_some]
  exact ⟨(expand_ok _ _).1,Nat.add_le_add L (expand_ok _ _).2⟩

theorem distinct_terms (h : 2^b ≤ (b+1)^r) (i : Fin n) :
    sourceTerms h i = ((List.finRange (2^b)).filter (fun j => i.val.testBit j.val)).map
      (fun j => word r (Naming.symbols h j)) := by
  apply List.Nodup.dedup
  have inj : Function.Injective (fun j => word r (Naming.symbols h j)) := by
    intro x y he
    exact (Naming.symbols h).injective (word_injective b r (congrArg exponents he))
  exact List.Nodup.map inj ((List.nodup_finRange _).filter _)

end Hazard.Build.Costed.Rates
