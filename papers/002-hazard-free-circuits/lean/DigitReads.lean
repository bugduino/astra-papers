import DigitJobs

/-! Read the state key, the color table and every hash coordinate
used by the parity filter. Input and bucket comparisons use unary digits. -/
namespace Hazard.Build.Costed.First
open Fast Public Direct.Flat Direct Packing Emit Recolor BinaryField.Scan Reads
variable {n k b a m : ℕ} {C U V : Type} {r : Reader (Fin n) C U V} {p : Plan (Fin n) C U V}

def byIndex {T : Type} (f : Fin n → T) (i : Fin n) :=
  let v := seek (List.ofFn f) i.val
  Job.mk (v.1.get (by rw [(seek_eq ..).1]; simp [i.isLt])) v.2

theorem index_ok {T : Type} (f : Fin n → T) (i : Fin n) :
    (byIndex f i).out = f i ∧ (byIndex f i).cost ≤ n := by
  constructor
  · have H := (seek_eq (List.ofFn f) i.val).1
    have e : (seek (List.ofFn f) i.val).1 = some (f i) := by
      simp [H,List.getElem?_ofFn,i.isLt]
    simp [byIndex,e]
  · exact (seek_index _ _).trans i.isLt

def colorAt (r : Reader (Fin n) C U V) (cs : List C) (start : C) (x : Digits)
    (block : Fin n → Fin m) (i : Fin n) :=
  let z := byIndex block i
  let c := shadeAt cs start x z.out
  let v := r.color c.out i
  Job.mk v.out (z.cost+c.cost+v.cost)

def colorTime (n m b : ℕ) := n + digitTime m b + probeTime n b

theorem color_ok (h : Reads.Correct r p (probeTime n b)) (cs : List C) (hc : cs.length ≤ palette b)
    (x : Digits) (block : Fin n → Fin m) (i : Fin n) (k : ℕ) :
    (colorAt r cs p.start x block i).out = combine block p.color (decode cs p.start m k x).1 i ∧
    (colorAt r cs p.start x block i).cost ≤ colorTime n m b := by
  have K := shade_ok cs hc p.start x (block i) k
  simp only [colorAt,colorTime,(index_ok block i).1]
  exact ⟨by rw [(h.color _ _).1,K.1];rfl,
    Nat.add_le_add (Nat.add_le_add (index_ok ..).2 K.2) (h.color _ _).2⟩

def sameBucket (hash : Bool → Fin n → Fin k) (j : Bool × Fin k)
    (c : Fin n → Job Color) (i u : Fin n) :=
  let r := c u
  let a := byIndex (hash j.1) u
  let q := tally a.out.val j.2.val
  let e := tally u.val i.val
  Job.mk (decide (r.out = paint j.1) && q.1 && !e.1) (r.cost+a.cost+q.2+e.2+5)

def filterTime (n k m b : ℕ) := colorTime n m b + n + k + n + 5

theorem bucket_ok (hash : Bool → Fin n → Fin k) (j : Bool × Fin k)
    (c : Fin n → Job Color) (hc : ∀ i, (c i).cost ≤ colorTime n m b) (i u : Fin n) :
    (sameBucket hash j c i u).out = decide ((c u).out = paint j.1 ∧ hash j.1 u = j.2 ∧ u ≠ i) ∧
    (sameBucket hash j c i u).cost ≤ filterTime n k m b := by
  have a := index_ok (hash j.1) u
  have q := tally_spec (hash j.1 u).val j.2.val
  have e := tally_spec u.val i.val
  simp only [sameBucket,a.1,filterTime]
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,q.1,Bool.not_eq_true',Bool.eq_false_iff,
      e.1,Fin.ext_iff,and_assoc,ne_eq]
  · exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hc u) a.2)
      (q.2.trans (hash j.1 u).isLt)) (e.2.trans u.isLt)) _

def otherJobs (hash : Bool → Fin n → Fin k) (j : Bool × Fin k)
    (c : Fin n → Job Color) (i : Fin n) :=
  select (sameBucket hash j c i) (List.finRange n)

theorem other_ok (hash : Bool → Fin n → Fin k)
    (c : Fin n → Job Color) (v : Fin n → Color)
    (hc : ∀ i, (c i).out = v i ∧ (c i).cost ≤ colorTime n m b) (i : Fin n) :
    (otherJobs hash (key hash v i) c i).out = rest (List.finRange n) hash v i ∧
    (otherJobs hash (key hash v i) c i).cost ≤ loop n (filterTime n k m b) := by
  have E := bucket_ok hash (key hash v i) c (fun u => (hc u).2) i
  constructor
  · simp only [otherJobs,select_eq,rest,fun u => (E u).1,fun u => (hc u).1]
  · exact (select_le _ _ _ (fun u _ => (E u).2)).trans (loop_le List.length_finRange.le le_rfl)

#print axioms other_ok

end Hazard.Build.Costed.First
