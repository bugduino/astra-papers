import Rounds

/-! The header, reachability and marked vertices as fixed formulas. -/
namespace Study003.Bounded
open Uniform Representation Domain Relation Code

def arc (x y : Term) : Form :=
  .bit .input (.add (.add .dim (.lit 1)) (.add y (.mul .dim x)))

def tag (b : Bool) (x : Term) : Form :=
  .bit .input (.add (.add .dim (.lit 1)) (.add (.mul .dim .dim)
    (if b then .add .dim x else x)))

def seed : Form := .eq (.reg 0) (.lit 0)
def flood : Form :=
  .or (.bit .vector (.reg 0))
    (.ex .base (.and (.bit .vector (.reg 0))
      (.or (arc (.reg 0) (.reg 1)) (arc (.reg 1) (.reg 0)))))

def script (answer : Form) : Code := ⟨seed,flood,answer⟩

variable (xs w : List Bool) (answer : Form) {n : ℕ}

theorem advancing (x : Fin (orderSize xs)) (hx : x.val = 0)
    (t : ℕ) (i : Fin (orderSize xs)) :
    (((script answer).rounds (prepare xs w) t).bits[i.val]?).getD false = true ↔
      i ∈ reach (edge xs) x t := by
  induction t generalizing i with
  | zero =>
    rw [rounds,get_fill (prepare xs w) _ i,reach,Finset.mem_singleton]
    change Holds (prepare xs w) [i.val] seed ↔ _
    simp [seed,Term.read,Fin.ext_iff,hx]
  | succ t ih =>
    let v := ((script answer).rounds (prepare xs w) t).bits
    let d := {prepare xs w with aux := v}
    change ((fill flood d).bits[i.val]?).getD false = true ↔ _
    rw [get_fill d flood i,reach,extend,Finset.mem_union,Finset.mem_filter]
    change Holds d [i.val] flood ↔ _
    simp only [flood,hor,hbit,hex,hand,arc,Span.size,Bank.bits,Term.read,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Finset.mem_univ,true_and]
    change (v[i.val]?.getD false = true ∨ ∃ j : Fin (orderSize xs), v[j.val]?.getD false = true ∧
      (edge xs j i = true ∨ edge xs i j = true)) ↔ _
    exact or_congr (ih i) (exists_congr fun j => and_congr_left' (ih j))

def connected : Form := .all .base (.bit .vector (.reg 0))

theorem connected_ok :
    Holds ((script answer).finalData xs w) [] connected ↔
      ∀ i : Fin (orderSize xs), reach (edge xs) i (orderSize xs) = Finset.univ := by
  simp only [connected,hall,hbit,Span.size,Bank.bits,Term.read,
    List.getElem?_cons_zero,Option.getD_some]
  constructor
  · intro h i
    have pos : 0 < orderSize xs := Nat.zero_lt_of_lt i.isLt
    let x : Fin (orderSize xs) := ⟨0,pos⟩
    have fromX (j : Fin (orderSize xs)) :
        EqvGen (fun u v => edge xs u v = true) x j :=
      (reaches _ x j).mp ((advancing xs w answer x rfl _ j).mp (h j))
    apply Finset.eq_univ_of_forall
    intro j
    exact (reaches _ i j).mpr (.trans _ _ _ (.symm _ _ (fromX i)) (fromX j))
  · intro h i
    have le : i.val < orderSize xs := i.isLt
    let x : Fin (orderSize xs) := ⟨0,Nat.zero_lt_of_lt le⟩
    apply (advancing xs w answer x rfl _ i).mpr
    exact Finset.mem_of_subset (h x).ge (Finset.mem_univ _)

def shape : Form :=
  .and (.eq .len (.add .dim (.add (.add (.mul .dim .dim) (.add .dim .dim)) (.lit 1))))
    (.and (.ex .base (.ex .base (arc (.reg 1) (.reg 0))))
      (.all .base (.all .base (.all .base
        (.neg (.and (arc (.reg 2) (.reg 1)) (arc (.reg 1) (.reg 0))))))))

def endpoints : Form :=
  .ex .base (.ex .base
    (.and (.neg (.eq (.reg 1) (.reg 0)))
      (.all .base
        (.and (.iffB (tag false (.reg 0)) (.eq (.reg 0) (.reg 2)))
          (.and (.iffB (tag true (.reg 0)) (.eq (.reg 0) (.reg 1)))
            (.and (.neg (arc (.reg 2) (.reg 0))) (.neg (arc (.reg 1) (.reg 0)))))))))

def header : Form := .and shape (.and connected endpoints)

def endSpec (n : ℕ) :=
  ∃ z : Bool → Fin n, z false ≠ z true ∧
    (∀ b i, marked xs b i = true ↔ i = z b) ∧ ∀ b y, ¬edge xs (z b) y = true

theorem ends (v : List Bool) :
    Holds ⟨xs,w,v,n⟩ [] endpoints ↔ endSpec xs n := by
  simp only [endpoints,hex,hand,hall,hneg,heq,hiff,hbit,arc,tag,Span.size,Bank.bits,
    Term.read,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    Bool.false_eq_true,if_false,if_true,← Fin.ext_iff]
  constructor
  · rintro ⟨i,j,ne,h⟩
    refine ⟨fun b => if b then j else i,ne,?_,?_⟩
    · intro b k
      cases b
      · exact (h k).1
      · exact (h k).2.1
    · intro b k
      cases b
      · exact (h k).2.2.1
      · exact (h k).2.2.2
  · rintro ⟨z,ne,h,g⟩
    exact ⟨z false,z true,ne,fun i => ⟨h false i,h true i,g false i,g true i⟩⟩

theorem header_ok :
    Holds ((script answer).finalData xs w) [] header ↔ accepts xs = true := by
  rw [header,hand,hand,connected_ok]
  let d := orderSize xs
  let v := ((script answer).rounds (prepare xs w) d).bits
  rw [show (script answer).finalData xs w = ⟨xs,w,v,d⟩ from rfl,ends]
  simp only [shape,hex,hand,hall,hneg,heq,hbit,arc,Span.size,Bank.bits,Term.read,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
    accepts,decide_eq_true_iff,and_assoc,bitCost,endSpec,edge,d]

#print axioms header_ok

end Study003.Bounded
