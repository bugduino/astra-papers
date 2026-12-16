import SeedRows

/-! Generate input words, enumerate all seeds, and materialize the
matrix products as a list of functions in the order used by shrink. -/
namespace Hazard.Build.Costed.Seeds
open Tables BinaryField BinaryField.Scan Hash
variable {a b m w u : ℕ}

def seeds (n : ℕ) := vectors ([0,1] : List Bit) 0 (List.finRange n)

theorem seeds_eq (n : ℕ) : (seeds n).out = words n :=
  vectors_eq _ _ _

theorem seeds_le {n : ℕ} (h : 2^n ≤ u) : (seeds n).cost ≤ vecTime u 2 u := by
  have hn : n ≤ u := (Nat.lt_two_pow_self (n:=n)).le.trans h
  exact Rates.vectors_raw _ _ _ (by decide) (List.length_finRange.le.trans hn) le_rfl
    ((words_size n).le.trans h)

def number (ws : List (Bits b)) (v : Bits b) :=
  let p := position v ws
  Job.mk (if h : p.out < 2^b then (⟨p.out,h⟩ : Fin (2^b)) else ⟨0,by positivity⟩) (p.cost+1)

theorem number_ok (v : Bits b) (h : 2^b ≤ u) :
    (number (words b) v).out = labels (words b) words_all (words_size b).le v ∧
    (number (words b) v).cost ≤ loop u (sameTime u)+1 := by
  have hb : b ≤ u := (Nat.lt_two_pow_self (n:=b)).le.trans h
  obtain ⟨eq,hp⟩ := position_ok v (words b) hb
  have valid : (position v (words b)).out < 2^b := by
    rw [eq,← words_size]
    exact List.idxOf_lt_length_iff.mpr (words_all _)
  constructor
  · rw [number,dif_pos valid]
    exact Fin.ext eq
  · exact Nat.succ_le_succ (hp.trans (loop_le ((words_size b).le.trans h) le_rfl))

def applySeed (inputs : List (Bits (a+1))) (outputs : List (Bits b))
    (s : Bits (a+b)) (i : Fin m) :=
  let x := Compare.fetch inputs i.val
  let y := product s (x.1.getD (fun _ => 0))
  let z := number outputs y.out
  Job.mk z.out (x.2+y.cost+z.cost)

def direct (h : m ≤ 2^(a+1)) (s : Bits (a+b)) (i : Fin m) :=
  let enc := Naming.takeFirst (words (a+1)) (words_nd _) (h.trans (words_size _).ge)
  labels (words b) words_all (words_size b).le (toeplitz s (enc i))

def cellTime (u : ℕ) := (u+1)+productTime u+(loop u (sameTime u)+1)

theorem apply_ok (h : m ≤ 2^(a+1)) (s : Bits (a+b)) (i : Fin m)
    (hi : 2^(a+1) ≤ u) (ho : 2^b ≤ u) (hs : 2^(a+b) ≤ u) :
    (applySeed (words (a+1)) (words b) s i).out = direct h s i ∧
    (applySeed (words (a+1)) (words b) s i).cost ≤ cellTime u := by
  let enc := Naming.takeFirst (words (a+1)) (words_nd _) (h.trans (words_size _).ge)
  have he : (Compare.fetch (words (a+1)) i.val).1 = some (enc i) := by
    rw [(Compare.fetch_ok _ _).1,List.getElem?_eq_getElem
      (i.isLt.trans_le (h.trans (words_size _).ge))]
    rfl
  have hl := (Compare.fetch_ok (words (a+1)) i.val).2.trans
    (Nat.succ_le_succ ((words_size _).le.trans hi))
  have p := product_ok s (enc i) ((Nat.lt_two_pow_self (n:=a+b)).le.trans hs)
  simp only [applySeed,he,Option.getD_some,p.1]
  exact ⟨(number_ok _ ho).1,Nat.add_le_add (Nat.add_le_add hl p.2) (number_ok _ ho).2⟩

def oneMap (m : ℕ) (inputs : List (Bits (a+1))) (outputs : List (Bits b)) (s : Bits (a+b)) :=
  let v := fill (List.finRange m) (applySeed inputs outputs s)
  Job.mk (fun i => (look (⟨0,by positivity⟩ : Fin (2^b)) i v.out).out) v.cost

theorem oneMap_ok (h : m ≤ 2^(a+1)) (s : Bits (a+b))
    (hi : 2^(a+1) ≤ u) (ho : 2^b ≤ u) (hs : 2^(a+b) ≤ u) :
    (oneMap m (words (a+1)) (words b) s).out = direct h s ∧
    (oneMap m (words (a+1)) (words b) s).cost ≤ loop u (cellTime u+1) := by
  have H (i) := apply_ok h s i hi ho hs
  exact ⟨funext (fun i => (fill_eq _ _ _ i (List.mem_finRange i)).trans (H i).1),
    (fill_spec _ _ _ (fun i => (H i).2)).2.trans
      (loop_le (List.length_finRange.le.trans (h.trans hi)) le_rfl)⟩

def family (m a b : ℕ) :=
  let x := seeds (a+1)
  let y := seeds b
  let s := seeds (a+b)
  let v := collect (oneMap m x.out y.out) s.out
  Job.mk v.out (x.cost+y.cost+s.cost+v.cost)

def familyTime (u : ℕ) :=
  let c := vecTime u 2 u
  c+c+c+loop u (loop u (cellTime u+1))

theorem family_ok (h : m ≤ 2^(a+1)) (hi : 2^(a+1) ≤ u) (ho : 2^b ≤ u) (hs : 2^(a+b) ≤ u) :
    (family m a b).out = (words (a+b)).map (direct (b:=b) h) ∧
    (family m a b).cost ≤ familyTime u := by
  have H (s : Bits (a+b)) := oneMap_ok h s hi ho hs
  simp only [family,seeds_eq,collect_eq,fun s => (H s).1]
  refine ⟨trivial,Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (seeds_le hi) (seeds_le ho)) (seeds_le hs)) ?_⟩
  exact (collect_le _ _ _ (fun i _ => (H i).2)).trans (loop_le ((words_size _).le.trans hs) le_rfl)

def shrinkRows (m w : ℕ) := family m (depth m) (depth (2*w^2)+1)

theorem shrink_ok (hm : 1 < m) (hm' : m+m ≤ u) (hb : bins w ≤ u) (hz : m*bins w ≤ u) :
    (shrinkRows m w).out = (shrink m w hm).val ∧ (shrinkRows m w).cost ≤ familyTime u := by
  obtain ⟨l,h⟩ := interval hm
  have hi : 2^(depth m+1) ≤ u := by rw [pow_succ]; omega
  have hs : 2^(depth m+(depth (2*w^2)+1)) ≤ u := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right (bins w) l.le).trans hz
  exact family_ok h hi hb hs

end Hazard.Build.Costed.Seeds
