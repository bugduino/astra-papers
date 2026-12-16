import ChoiceOrder

/-! Generate exactly the block labels a profile permits. Index
search works on the explicit sorted list of pairs. -/
namespace Hazard.Build.Costed.ScheduleRows
open Fast Public Packing Tables BinaryField.Scan
variable {n k b : ℕ}

def partKey (v : Profile k b) (p : Parts v) := [p.fst.val,p.snd.val]

theorem part_inj (v : Profile k b) : Function.Injective (partKey v) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  simp only [partKey,List.cons.injEq] at he
  have := Fin.ext he.1
  subst j
  rw [Fin.ext he.2.1]

def groupParts (v : Profile k b) (i : Group k b) :=
  collect (fun j => Job.mk (⟨i,j⟩ : Parts v) 1) (List.finRange ((v.val i).val/b+1))

def rawParts (v : Profile k b) := gather (groupParts v) (List.finRange (k/b+1))

theorem parts_all (v : Profile k b) (p : Parts v) : p ∈ (rawParts v).out := by
  obtain ⟨i,j⟩ := p
  simp only [rawParts,gather_eq,groupParts,collect_eq]
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

theorem raw_length (v : Profile k b) :
    (rawParts v).out.length = Fintype.card (Parts v) := by
  simp only [rawParts,gather_eq,groupParts,collect_eq,List.length_flatMap,List.length_map,
    List.length_finRange,Parts,Fintype.card_sigma,Fintype.card_fin,Packing.Group]
  rw [← List.ofFn_eq_map,Fin.sum_ofFn]

theorem raw_price (v : Profile k b) :
    (rawParts v).cost ≤ (rawParts v).out.length * (5+4) + 1 := by
  apply gather_le
  · intro i
    unfold groupParts
    rw [collect_eq,List.length_map]
    refine (collect_le _ _ 1 (fun _ _ => le_rfl)).trans ?_
    rw [List.length_finRange,loop]
    simp only [Nat.succ_mul]
    omega
  · intro i
    simp [groupParts,collect_eq]

theorem part_limit (v : Profile k b) (p : Parts v) :
    ∀ x ∈ partKey v p, x ≤ k := by
  intro x hx
  simp only [partKey,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl
  · exact (Nat.le_of_lt_succ p.fst.isLt).trans (Nat.div_le_self _ _)
  · exact (Nat.le_of_lt_succ p.snd.isLt).trans ((Nat.div_le_self _ _).trans
      (Nat.le_of_lt_succ (v.val p.fst).isLt))

def sortedParts (v : Profile k b) :=
  let r := rawParts v
  let t := measuredOrder (partKey v) (before below) r.out
  Job.mk t.out (r.cost+t.cost)

def sortTime (k b : ℕ) := blockLimit k b * (5+4) + 1 + comparisons (blockLimit k b) (lineCap 2 k)

theorem sorted_ok (v : Profile k b) (hb : 1 ≤ b) :
    (sortedParts v).out = (orderedList (partKey v) (part_inj v)).val ∧
    (sortedParts v).cost ≤ sortTime k b := by
  have L : (rawParts v).out.length ≤ blockLimit k b :=
    (raw_length v).le.trans (parts_count v hb)
  have H := measured_ok (partKey v) (part_inj v) (before below)
    (before_ok (fun x y => (below_spec x y).1))
    (fun p q => line_le (n:=2) le_rfl (part_limit v p) (part_limit v q))
    _ (parts_all v) L
  exact ⟨H.1,Nat.add_le_add ((raw_price v).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ L) _)) H.2⟩

def pairFee (k : ℕ) := 2*(k+4)+1

theorem pairFee_small : Small (fun x => pairFee x.k) :=
  ((number 2).times (smallK.add (number 4))).add (number 1)

def locatePart {v : Profile k b} (p : Parts v) : List (Parts v) → Job ℕ
  | [] => ⟨0,1⟩
  | z :: zs =>
    let r := Direct.Flat.same (partKey v z) (partKey v p)
    if r.1 then ⟨0,r.2+1⟩ else
      let q := locatePart p zs
      ⟨q.out+1,q.cost+r.2+3⟩

theorem locate_ok {v : Profile k b} (p : Parts v) (ps : List (Parts v)) :
    (locatePart p ps).out = ps.idxOf p ∧ (locatePart p ps).cost ≤ loop ps.length (pairFee k) := by
  induction ps with
  | nil => simp [locatePart,loop]
  | cons z zs ih =>
    obtain ⟨e,l⟩ := Direct.Flat.same_spec (partKey v z) (partKey v p) k (part_limit v z)
    change _ ≤ pairFee k at l
    rw [locatePart,List.idxOf_cons]
    split
    next h =>
      have : z = p := part_inj v (e.mp h)
      subst z
      simp only [loop,List.length_cons,Nat.succ_mul,beq_self_eq_true,if_true]
      exact ⟨rfl,by omega⟩
    next h =>
      have ne : z ≠ p := by rintro rfl; exact h (e.mpr rfl)
      have e : (z == p) = false := by simp [ne]
      simp [e,ih.1]
      simp only [loop,List.length_cons,Nat.succ_mul] at *
      omega

def readPart (v : Profile k b) (hb : 1 ≤ b) (p : Parts v) (ps : List (Parts v))
    (ok : ps = (sortedParts v).out) :=
  let q := locatePart p ps
  have he : ps = (orderedList (partKey v) (part_inj v)).val := ok.trans (sorted_ok v hb).1
  have h : q.out < blockLimit k b := by
    rw [show q.out = _ from (locate_ok p ps).1,he]
    exact (partLabels v hb p).isLt
  Job.mk (⟨q.out,h⟩ : Fin (blockLimit k b)) (q.cost+1)

theorem readPart_ok (v : Profile k b) (hb : 1 ≤ b) (p : Parts v) :
    (readPart v hb p (sortedParts v).out rfl).out = partLabels v hb p ∧
    (readPart v hb p (sortedParts v).out rfl).cost ≤ loop (blockLimit k b) (pairFee k) + 1 := by
  have r := locate_ok p (sortedParts v).out
  constructor
  · apply Fin.ext
    change (locatePart p (sortedParts v).out).out = _
    rw [r.1,(sorted_ok v hb).1]
    rfl
  · refine Nat.add_le_add_right (r.2.trans (loop_le ?_ le_rfl)) 1
    rw [(sorted_ok v hb).1,(orderedList (partKey v) (part_inj v)).property.2]
    exact parts_count v hb

theorem labels_small : Small (fun x => blockLimit x.k (Packing.width x.n)) := by
  apply dominated ((smallK.add (number 1)).add smallK)
  intro x
  unfold blockLimit
  have := Nat.div_le_self x.k (Packing.width x.n)
  omega

theorem sort_small : Small (fun x => sortTime x.k (Packing.width x.n)) := by
  have s := labels_small
  have K := smallK.add (number 1)
  exact ((s.times (number (5+4))).add (number 1)).add
    (comparisons_small s (loop_small (number 2) (K.add K)))

def storeLabels (hb : 1 ≤ b) (f : Hashes n k) (v : Profile k b)
    (ps : List (Parts v)) (ok : ps = (sortedParts v).out) {H : Maps n} (c : Choices H v) :=
  let d : Fin (blockLimit k b) := ⟨0,Nat.add_pos_left (Nat.succ_pos _) _⟩
  let a := fill (List.finRange n) fun i => readPart v hb (divide (coarse b f) c i) ps ok
  Job.mk (fun i => (look d i a.out).out) a.cost

def blockStoreTime (n k b : ℕ) := loop n (loop (blockLimit k b) (pairFee k) + 1 + 1)

theorem storeLabels_ok (hb : 1 ≤ b) (f : Hashes n k) (v : Profile k b) {H : Maps n}
    (c : Choices H v) :
    (storeLabels hb f v (sortedParts v).out rfl c).out =
      (fun i => partLabels v hb (divide (coarse b f) c i)) ∧
    (storeLabels hb f v (sortedParts v).out rfl c).cost ≤ blockStoreTime n k b := by
  let d : Fin (blockLimit k b) := ⟨0,Nat.add_pos_left (Nat.succ_pos _) _⟩
  let r := fun i => readPart v hb (divide (coarse b f) c i) (sortedParts v).out rfl
  constructor
  · funext i
    exact (fill_eq (List.finRange n) r d i (List.mem_finRange _)).trans (readPart_ok v hb _).1
  · have H := (fill_spec (List.finRange n) r (loop (blockLimit k b) (pairFee k)+1)
      (fun i => (readPart_ok v hb _).2)).2
    rw [List.length_finRange] at H
    exact H

theorem blockStore_small : Small (fun x => blockStoreTime x.n x.k (Packing.width x.n)) :=
  loop_small smallN (((loop_small labels_small pairFee_small).add (number 1)).add (number 1))

end Hazard.Build.Costed.ScheduleRows
