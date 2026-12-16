import IndexPolynomial
import FieldList

/-! Initial hashing, including field setup, every evaluation,
the bitwise search for its index and the first Toeplitz family. -/
namespace Hazard.Build.Costed.First
open Fast Public Tables BinaryField BinaryField.Scan Resolver Packing
variable {n L w u : ℕ} {m : Modulus}

def hashOne (xs : List (Elem m)) (all : ∀ i, i ∈ xs) (L : ℕ)
    (t : Elem m) (g : Fin xs.length → Fin (bins w)) (i : Fin n) :=
  let v := nameAt t i L
  let j := rank xs all v.out
  Job.mk (g j.out) (v.cost+j.cost+1)

def hashRow (xs : List (Elem m)) (all : ∀ i, i ∈ xs) (n L w : ℕ)
    (t : Elem m) (g : Fin xs.length → Fin (bins w)) :=
  let a := fill (List.finRange n) (hashOne xs all L t g)
  let d : Fin (bins w) := ⟨0,by unfold bins; positivity⟩
  Job.mk (fun i => (look d i a.out).out) a.cost

def rowCap (u : ℕ) := loop u (polynomialTime u+rankTime u+1+1)

structure Room (xs : List (Elem m)) (n L w u : ℕ) : Prop where
  dim : m.d+1 ≤ u
  bits : count m.d ≤ u
  size : n ≤ u
  digits : L ≤ u
  entries : xs.length+xs.length ≤ u
  bins : Tables.bins w ≤ u
  grid : xs.length*Tables.bins w ≤ u

variable {xs : List (Elem m)}

theorem row_ok (all : ∀ i, i ∈ xs) (h : Room xs n L w u) (t : Elem m)
    (g : Fin xs.length → Fin (bins w)) :
    (hashRow xs all n L w t g).out = (fun i => g (labels xs all le_rfl (evaluate t i L))) ∧
    (hashRow xs all n L w t g).cost ≤ rowCap u := by
  have H (i : Fin n) := rank_ok xs all (nameAt t i L).out h.dim
    ((Nat.le_add_right _ _).trans h.entries)
  constructor
  · funext i
    simp only [hashRow,fill_eq _ _ _ i (List.mem_finRange i),hashOne,(H i).1]
    rw [name_eq]
  · have c (i : Fin n) : (hashOne xs all L t g i).cost ≤ polynomialTime u+rankTime u+1 :=
      Nat.succ_le_succ (Nat.add_le_add (name_le _ _ _ h.dim h.bits h.size h.digits) (H i).2)
    exact (fill_spec _ _ _ c).2.trans (loop_le (List.length_finRange.le.trans h.size) le_rfl)

def sweep (xs : List (Elem m)) (all : ∀ i, i ∈ xs) (L w n : ℕ) :=
  let f := Seeds.shrinkRows xs.length w
  let v := pairUp xs f.out (hashRow xs all n L w)
  Job.mk v.out (v.cost+f.cost)

def sweepTime (u : ℕ) := pairTime u u (rowCap u) + Seeds.familyTime u

theorem sweep_ok (all : ∀ i, i ∈ xs) (h : Room xs n L w u) (hm : 1 < xs.length) :
    (sweep xs all L w n).out =
      (xs ×ˢ (shrink xs.length w hm).val).map (fun z i =>
        z.2 (labels xs all le_rfl (evaluate z.1 i L))) ∧
    (sweep xs all L w n).cost ≤ sweepTime u := by
  obtain ⟨eq,hc⟩ := Seeds.shrink_ok hm h.entries h.bins h.grid
  have v := row_ok all h
  have size : (shrink xs.length w hm).val.length ≤ u := by
    change ((words (depth xs.length+(depth (2*w^2)+1))).map _).length ≤ u
    rw [List.length_map,words_size,pow_add]
    exact (Nat.mul_le_mul_right _ (interval hm).1.le).trans h.grid
  simp only [sweep,eq,pair_eq,fun t g => (v t g).1]
  refine ⟨rfl,Nat.add_le_add ?_ hc⟩
  exact (pair_le _ _ _ _ (fun t _ g _ => (v t g).2)).trans
    (pair_mono ((Nat.le_add_right _ _).trans h.entries) size le_rfl)

theorem sweep_small {f : Input → ℕ} (a : Small f) :
    Small (fun x => sweepTime (f x)) := by
  have one := number 1
  have p := a.add one
  have r := ((loop_small a (loop_small a ((p.add p).add one))).add a).add one
  have row := loop_small a ((((polynomial_small a).add r).add one).add one)
  exact ((loop_small (a.times a) row).add (loop_small a (loop_small a (number 3)))).add
    (Seeds.family_small a)

def initialRows (n w L : ℕ) :=
  let m := Elem.modulus (w^2*L)
  let q := Listing.build m
  let v := sweep q.out (Listing.build_all m) L w n
  Job.mk v.out (v.cost + ((prepare m.d).cost + (choose m.d).cost) + q.cost)

def scale (n k l : ℕ) :=
  let d := k^2*l
  let t := 4*k^2
  n+l+4*d+t+(2*d)*t+(2*d)^2*t+2^(32*k)

theorem initial_ok (lp : 0 < L) (wp : 0 < w) (bits : n ≤ 2^L)
    {k l : ℕ} (wk : w ≤ k) (ll : L ≤ l) :
    let m := Elem.modulus (w^2*L)
    let h := Elem.dimension (w^2*L) (Nat.mul_pos (Nat.pow_pos wp) lp)
    let u := scale n k l
    (initialRows n w L).out = (Tables.initial L w n lp wp bits (Elem m) (Elem.entries m)
      (List.nodup_dedup _) Elem.mem_entries h.1 h.2).val ∧
    (initialRows n w L).cost ≤ sweepTime u + maxRow u + Listing.time u := by
  let m := Elem.modulus (w^2*L)
  let xs := Elem.entries m
  have positive : 0 < w^2*L := Nat.mul_pos (Nat.pow_pos wp) lp
  have size := Elem.dimension _ positive
  have card : xs.length = Fintype.card (Elem m) := by
    have e : xs.toFinset = Finset.univ := by ext; simp [xs,Elem.mem_entries]
    rw [← List.toFinset_card_of_nodup (show xs.Nodup from List.nodup_dedup _),e,Finset.card_univ]
  have lt : 1 < xs.length := by rw [card];exact lt_of_le_of_lt positive size.1
  have d := Nat.mul_le_mul (Nat.pow_le_pow_left wk 2) ll
  have e : xs.length ≤ 2*(k^2*l) := card.le.trans (size.2.trans (Nat.mul_le_mul_left _ d))
  have a : m.d ≤ 2*(k^2*l) := (sizes _ positive).1.trans (Nat.mul_le_mul_left _ d)
  have c : count m.d ≤ 4*(k^2*l) := (sizes _ positive).2.trans (Nat.mul_le_mul_left _ d)
  have v := (range_bins wp).2.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wk _))
  have t := Nat.mul_le_mul e v
  have pos := positive.trans_le d
  have h : Room xs n L w (scale n k l) := by
    clear card size positive lt
    have A := Nat.zero_le ((2*(k^2*l))^2*(4*k^2))
    have B := Nat.zero_le (2^(32*k))
    have C := Nat.zero_le (4*k^2)
    have D := Nat.zero_le ((2*(k^2*l))*(4*k^2))
    dsimp only [scale]
    constructor
    · exact le_trans (show m.d+1 ≤ 4*(k^2*l) by omega) (by omega)
    · exact c.trans (by omega)
    · omega
    · omega
    · exact (Nat.add_le_add e e).trans (by omega)
    · exact v.trans (by omega)
    · exact t.trans (by omega)
  obtain ⟨eq,hc⟩ := sweep_ok Elem.mem_entries h lt
  have setup : (prepare m.d).cost + (choose m.d).cost ≤ rowTime m.d := by
    have H := charge m.d m.f m.f m.f
    unfold rowTime Expr.price
    omega
  have e : sweep (Listing.build m).out (Listing.build_all m) L w n =
      sweep (Elem.entries m) Elem.mem_entries L w n := by
    exact (show ∀ (ys : List (Elem m)) (g : ∀ i, i ∈ ys), ys = Elem.entries m →
      sweep ys g L w n = sweep (Elem.entries m) Elem.mem_entries L w n from
      by rintro ys g rfl; rfl) _ _ (Listing.build_eq m)
  rw [← e] at eq hc
  exact ⟨eq,Nat.add_le_add (Nat.add_le_add hc (setup.trans (row_le h.dim h.bits)))
    (Listing.build_le (m:=m) h.dim h.bits)⟩

end Hazard.Build.Costed.First
