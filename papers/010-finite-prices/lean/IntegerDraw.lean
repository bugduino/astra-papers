import LexBoth
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {J I P C D U' O Q E : Type} [Fintype I] [Fintype J] [Fintype P]
  [Fintype D] [Fintype U'] [Fintype O] [Fintype Q] [Fintype E]
  {T k t b a d e w H M l : ℕ}

def zsign (b : Bool) : ℤ := if b then 1 else -1
def chargeInt (q : P → J) (bits : P → Bool) (bound : ℕ) (j : J) : ℤ :=
  bound * ∑ i, if q i = j then zsign (bits i) else 0
def integerEval (ix : I → J) (z : Sample I D T d) (rows : D → I → ℕ)
    (pin : J → ℤ) (j : J) : ℤ :=
  let y := z.1.2
  let a := z.1.1
  let v := z.2.2.1
  pin j + (∑ u, (z.2.1 u).val * (∑ i, if ix i = j then (rows u i:ℤ) else 0)) +
    (∑ r, ((level T r:ℤ) + (v r).val) *
      (if ix (a r) = j then zsign (y (a r)) else 0)) +
    (∑ i, if ix i = j then 4*(T:ℤ)*zsign (y i) else 0) +
    (∑ i, (z.2.2.2 i).val * (if ix i = j then (1:ℤ) else 0))

lemma chargeInt_eq (q : P → J) (bits : C → P → Bool) (M) (c) (j) :
    (chargeInt q (bits c) M j:ℝ) = lockPrice q bits M c j := by
  simp [lockPrice,chargeInt,extend,zsign,signs]

def RowsOf (A : Data I P D H) (rows : D → I → ℕ) :=
  ∀ r j, A.rows r j = (rows r j:ℝ)
lemma integerEval_eq (L : Scheme I J D C) (z : Sample I D T d)
    (rows : D → I → ℕ) (pin : J → ℤ)
    (h : ∀ r i, L.H r i = (rows r i:ℝ))
    (p : ∀ j, (pin j:ℝ) = L.pin (L.report z.1.2) j) (j : J) :
    (integerEval L.ix z rows pin j:ℝ) = point L z j := by
  have hh : univ.filter (fun i : Fin d => i.val < d) = univ := by ext; simp
  simp [integerEval,point,query,tipped,before,center,draw,reportRows,extend,shift,h,p,
    amplitude,unitRows,axis,sign,zsign,hh,sum_apply]
lemma placed_eq (A : Data I P D H) {F : Finset (V J)}
    (p : FiberMap I J U' (P → Bool) F A.report)
    (rows : D → I → ℕ) (h : RowsOf A rows) (B : ℕ) (z : Sample I D (grid B) d) (j) :
    (integerEval p.ix z rows (chargeInt p.q (p.bits (A.report z.1.2))
      (lockSize J D H (grid B) d)) j:ℝ) = point (A.place p B d) z j :=
  integerEval_eq (A.place p B d) z rows _ h (chargeInt_eq p.q p.bits _ _) j

def groupInts (G : Groups I D) (u : D) (j : I) := if j ∈ G u then 1 else 0
lemma groupInts_eq (G : Groups I D) (cap : ∀ i, (G i).card ≤ 16384) :
    RowsOf (groupData G cap) (groupInts G) := by
  intro r j
  simp [groupData,groupRow,groupInts]
def joinedInts (G : Groups I D) (p : Routes I l t) (v : Fields l k t b a) :
    D ⊕ Row l b a → I → ℕ :=
  Sum.elim (groupInts G) (fun u i => viewSum p v (fun j => decide (j=i)) u)
lemma joinedInts_eq (G : Groups I D) (cap : ∀ i, (G i).card ≤ 16384)
    (p : Routes I l t) (v : Fields l k t b a)
    (wide : t*(2*k)*(2*t^100)^4 < 2^w) :
    RowsOf (joined G cap p v wide) (joinedInts G p v) := by
  rintro (r|r) i
  · exact groupInts_eq G cap r i
  · exact view_at _ _ _ _
#print axioms placed_eq
#print axioms joinedInts_eq
end
end Astra.Finite
