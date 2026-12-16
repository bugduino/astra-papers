import DigitReads

/-! Indexed state transitions inside the signed bank. The cost of
preparing a lookup is distinct from the scan of the preceding row. -/
namespace Hazard.Build.Costed.First
open Fast Public Direct.Flat Direct Packing Emit Recolor BinaryField.Scan Reads
variable {n k b a m : ℕ} {C U V : Type} {r : Reader (Fin n) C U V} {p : Plan (Fin n) C U V}

def charge (z : Job Digits) (l : Slots Digits) : Bill (Fin n) :=
  let v := getBill (I:=Fin n) l z.out
  (v.1,v.2+z.cost)

def replyTime (n m b : ℕ) := changeTime m (Keys.shadeCost n b) b + probeTime n b

theorem resolve_cost [DecidableEq C] (h : Reads.Correct r p (probeTime n b))
    (t : Keys.Test C (Keys.shadeCost n b)) (cs : List C) (hc : cs.length ≤ palette b)
    (old : C) (i : Fin n) (j : Fin m) (x : Digits) (s : Bool) (l : Slots Digits) :
    Surcharge
      (Reads.resolve r p old i (paint s) (fun u => charge (changeKey t cs x j u s) l))
      (moveBill p old i (paint s) (fun u => getBill l (Direct.Flat.update x j.val (cs.idxOf u) s)))
      (treeFee p.first.length p.second.length (replyTime n m b)) := by
  apply Reads.pairs
  intro u v
  apply Reads.pairs
  intro w y
  obtain ⟨eq,hq⟩ := h.answer old i (paint s) u v w y
  simp only [eq]
  cases p.resolve old i (paint s) u v w y with
  | inl z =>
    simp only [Surcharge,replyTime]
    exact ⟨trivial,by omega⟩
  | inr z =>
    obtain ⟨E,L⟩ := change_ok t cs hc x j z s
    simp only [charge,E,Surcharge,replyTime]
    exact ⟨trivial,by omega⟩

def bankItem (t : Keys.Test C a) (r : Reader (Fin n) C U V) (cs : List C)
    (p : Plan (Fin n) C U V) (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) (msg : Pair k) (i : Fin n) (a : Bool) : Bill (Fin n) :=
  let c := colorAt r cs p.start x block
  let g := c i
  if g.out = .U then
    let s := !a
    let e := available x k s
    let j := byIndex block i
    let u := shadeAt cs p.start x j.out
    let work := if e.out then
        Reads.resolve r p u.out i (paint s) (fun v => charge (changeKey t cs x j.out v s) l)
      else (constant (!s),0)
    (binary s work.1 (input i a),work.2+g.cost+e.cost+j.cost+u.cost+3)
  else
    let bit := decide (g.out = .A)
    let slot := byIndex (hash bit) i
    let j := (bit,slot.out)
    let v := otherJobs hash j c i
    let rep := byIndex (fun u => msg (!bit) (bit,u)) slot.out
    (binary bit (Direct.parity v.out (twist rep.out a)) (input i a),
      g.cost+v.cost+slot.cost+rep.cost+3)

def itemTime (n k m b : ℕ) :=
  treeFee (msgSlots b) (msgSlots b) (replyTime n m b) + colorTime n m b +
    6+n+digitTime m b+3+loop n (filterTime n k m b)+k

theorem item_ok [DecidableEq C] (h : Reads.Correct r p (probeTime n b)) (sm : p.Small b)
    (t : Keys.Test C (Keys.shadeCost n b)) (cs : List C) (hc : cs.length ≤ palette b)
    (hash : Bool → Fin n → Fin k) (block : Fin n → Fin m)
    (l : Slots Digits) (x : Digits) (msg : Pair k) (i : Fin n) (a : Bool) :
    Surcharge (bankItem t r cs p hash block l x msg i a) (litBill cs p hash block l x msg i a)
      (itemTime n k m b) := by
  let z := decode cs p.start m k x
  let c := combine block p.color z.1
  have E (u : Fin n) : (colorAt r cs p.start x block u).out = c u ∧
      (colorAt r cs p.start x block u).cost ≤ colorTime n m b := color_ok h cs hc x block u k
  have G := (E i).2
  simp only [bankItem,litBill,← show z = decode cs p.start m k x from rfl,
    ← show c = combine block p.color z.1 from rfl,(E i).1,itemTime]
  by_cases hu : c i = .U
  · have D := shade_ok cs hc p.start x (block i) k
    have I := index_ok block i
    have Y := available_ok cs p.start x m k (!a)
    simp only [if_pos hu,I.1,D.1,Y.1,decide_eq_true_eq,
      ← show z = decode cs p.start m k x from rfl]
    have := I.2
    have := D.2
    have := Y.2
    by_cases q : 0 < remaining z.2 (!a)
    · rw [if_pos q,if_pos q]
      have H := resolve_cost h t cs hc (z.1 (block i)) i (block i) x (!a) l
      have L := H.2.trans (Nat.add_le_add_left (treeFee_le sm.1 sm.2) _)
      simp only [Surcharge,H.1]
      exact ⟨trivial,by omega⟩
    · simp only [if_neg q,Surcharge]
      exact ⟨trivial,by omega⟩
  · have H := other_ok hash _ c E i
    let j := key hash c i
    have L := (index_ok (hash j.1) i).2
    have R := (index_ok (fun u => msg (!j.1) (j.1,u)) j.2).2
    simp only [if_neg hu,(index_ok _ _).1,key,Surcharge]
    dsimp only [j,key] at L R H
    exact ⟨by rw [H.1],by have := H.2;omega⟩

#print axioms item_ok

end Hazard.Build.Costed.First
