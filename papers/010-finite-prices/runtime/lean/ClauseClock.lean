import AllFinite
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {m n a b l : α → ℕ}

open Astra.CNF
def fetch {l : ℕ} (q : Bits l) (a c : ℕ) :=
  (clauses l c).get (window q a (c * stride l))
def headOf {l : ℕ} (q : Bits l) :=
  (header l).get (window q 0 (front l))

lemma headTime {w : ∀ x, Bits (l x)} (d : Domain Γ (fun x => Fin (l x))) (h : Read Γ w) :
    Fast Γ (fun x => (headOf (w x)).1.val) ∧ Fast Γ (fun x => (headOf (w x)).2.val) := by
  have r := h.window d (.num 0) (fun x => front (l x))
  unfold front at r
  exact ⟨r.left.msb d.width,(r.right d.width.length).msb d.width⟩

lemma Domain.stride (d : Domain Γ (fun x => Fin (l x))) :
    Fast Γ (fun x => CNF.stride (l x)) :=
  (Fast.num 3).mul ((Fast.num 1).add d.four.width.length)

theorem fetchTime {w : ∀ x, Bits (l x)} (d : Domain Γ (fun x => Fin (l x))) (h : Read Γ w)
    (u : Fast Γ a) (i : ∀ x, Fin (n x)) (j : α → Fin 3)
    (p : Fast Γ (fun x => (i x).val)) (s : Fast Γ (fun x => (j x).val)) :
    Fast Γ (fun x => Radix.key _ (fetch (w x) (a x) (n x) (i x) (j x)).1) ∧
    Fast Γ (fun x => (fetch (w x) (a x) (n x) (i x) (j x)).2.val) := by
  have r := h.window d u (fun x => n x * CNF.stride (l x))
  have b := r.array d.stride i p
  unfold CNF.stride at b
  have z := b.array ((Fast.num 1).add d.four.width.length) j s
  have e : Ext Γ Γ id := ⟨fun h => h,fun h => h⟩
  exact ⟨z.left e (fun _ => 0) (.num 0),(z.right (.num 1)).msb d.four.width⟩

lemma more {l : ℕ} (q : Bits l) (a c : ℕ) (i : Fin c) (j : Fin 3) :
    fetch q a (c+1) i.castSucc j = fetch q a c i j := rfl

def checkAt {l n : ℕ} (q : Bits l) (v : Bits (4*l)) (a : ℕ) (i : Fin n) :=
  (∀ j, 1 ≤ (fetch q a n i j).2.val ∧ (fetch q a n i j).2.val ≤ 4*l) ∧
  ∃ j, ∃ k : Fin (4*l), k.val+1 = (fetch q a n i j).2.val ∧ v k ≠ (fetch q a n i j).1

lemma bodyPlus {l : ℕ} (q : Bits l) (v : Bits (4*l)) (a c : ℕ) :
    (∀ i : Fin (c+1), i.val < c → checkAt q v a i) ↔ body (fetch q a c) v := by
  have eq (i : Fin c) : checkAt q v a i.castSucc ↔ checkAt q v a i := by
    simp only [checkAt,more]
  constructor
  · intro h
    have hh (i : Fin c) := (eq i).mp (h i.castSucc i.isLt)
    exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩
  · intro h i hi
    let j : Fin c := ⟨i.val,hi⟩
    exact (eq j).mpr ⟨h.1 j,h.2 j⟩

theorem atTime {w : ∀ x, Bits (l x)} {v : ∀ x, Bits (4*l x)}
    (d : Domain Γ (fun x => Fin (l x))) (h : Read Γ w) (r : Read Γ v)
    (u : Fast Γ a) (i : ∀ x, Fin (n x)) (p : Fast Γ (fun x => (i x).val)) :
    Test Γ (fun x => checkAt (w x) (v x) (a x) (i x)) := by
  unfold checkAt
  have t := Domain.fixed Γ (Fin 3)
  apply Test.and
  · apply allFin t
    intro β Δ g e j k
    have f := (fetchTime (w:=fun y => w (g y)) (d.extend e) (h.extend e) (e.fast u) (fun y => i (g y)) j (e.fast p) k).2
    exact ((Fast.num 1).le f).and (f.le (e.fast d.four.length))
  · apply someFin t
    intro β Δ g e j k
    have f := fetchTime (w:=fun y => w (g y)) (d.extend e) (h.extend e) (e.fast u) (fun y => i (g y)) j (e.fast p) k
    apply someFin (d.four.extend e)
    intro γ Ξ z ez b kb
    have y := r (e.comp ez) b kb
    exact ((kb.add (.num 1)).eq (ez.fast f.2)).and
      (((y.eq (ez.fast f.1)).iff (fun _ => (Radix.inj Bool).eq_iff)).not)

end
end PriceTime
