import WriteBits
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {m n a b l : α → ℕ}

open Astra.CNF
lemma Domain.times (d : Domain Γ (fun x => Fin (m x))) (h : Domain Γ (fun x => Fin (n x))) :
    Domain Γ (fun x => Fin (m x * n x)) :=
  ⟨d.length.mul h.length,d.bound.mul h.bound,fun _ => Nat.mul_pos (d.pos _) (h.pos _)⟩
lemma Domain.plusFin (d : Domain Γ (fun x => Fin (m x))) (h : Domain Γ (fun x => Fin (n x))) :
    Domain Γ (fun x => Fin (m x + n x)) :=
  ⟨d.length.add h.length,d.bound.add h.bound,fun _ => Nat.add_pos_left (d.pos _) _⟩

def Literals (Γ : Ctx α) (F : ∀ x, Formula (4*l x) (n x)) : Prop :=
  ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g →
  ∀ i : ∀ y, Fin (n (g y)), Fast Δ (fun y => (i y).val) →
  ∀ j : β → Fin 3, Fast Δ (fun y => (j y).val) →
  Fast Δ (fun y => Radix.key _ (F (g y) (i y) (j y)).1) ∧ Fast Δ (fun y => (F (g y) (i y) (j y)).2.val)

lemma writeBody {F : ∀ x, Formula (4*l x) (n x)}
    (d : Domain Γ (fun x => Fin (l x))) (h : Literals Γ F) :
    Read Γ (fun x => (clauses (l x) (n x)).put (CNF.digits (L:=l x) (F x) le_rfl)) := by
  let code (x : α) (i : Fin (n x)) (j : Fin 3) := (CNF.digit.pair (msb (CNF.width (4*l x)))).put
    (CNF.digits (L:=l x) (F x) le_rfl i j)
  refine Read.many (v:=fun x i j => code x i (finProdFinEquiv.symm j).1
    (finProdFinEquiv.symm j).2) d.stride ?_
  intro β Δ g e i ki
  refine Read.many (v:=fun y => code (g y) (i y))
    ((Fast.num 1).add (e.fast d.four.width.length)) ?_
  intro γ Ξ r f j kj
  have z := h (e.comp f) (fun u => i (r u)) (f.fast ki) j kj
  let val (u : γ) := CNF.digits (L:=l (g (r u))) (F (g (r u))) le_rfl (i (r u)) (j u)
  have w := d.four.width.extend (e.comp f)
  refine Read.cat (v:=fun u => CNF.digit.put (val u).1)
    (w:=fun u => (msb _).put (val u).2) (Domain.fixed _ (Fin 1)) w ?_
    (writeMSB (j:=fun u => (val u).2) w (z.2.add (.num 1)))
  intro ρ Θ a t b k
  exact t.fast z.1

theorem writeFormula {F : ∀ x, Formula (4*l x) (n x)}
    (d : Domain Γ (fun x => Fin (l x))) (c : Domain Γ (fun x => Fin (n x)))
    (f : ∀ x, need (l x) (n x) ≤ l x) (h : Literals Γ F) :
    Read Γ (fun x => encode (F x) le_rfl (f x)) := by
  let z (x : α) := initial (l x) (n x) (clauses_fit (f x))
  have a : Read Γ (fun x => (header (l x)).put (z x)) :=
    Read.cat (v:=fun x => (msb _).put (z x).1) (w:=fun x => (msb _).put (z x).2)
      d.width d.width (writeMSB (j:=fun x => (z x).1) d.width (.num 0))
        (writeMSB (j:=fun x => (z x).2) d.width c.length)
  have t := (Domain.fixed Γ (Fin 3)).times ((Domain.fixed Γ (Fin 1)).plusFin d.four.width)
  exact Read.pad (d.width.plusFin d.width) (c.times t) a (writeBody (F:=F) d h) l

theorem lockTime {v : ∀ x, Bits (l x)} (d : Domain Γ (fun x => Fin (l x))) (h : Read Γ v) :
    Fast Γ (fun x => Radix.key _ (CNF.lock (v x))) := by
  have t := Domain.fixed Γ (Fin 1)
  apply (d.plus t).tabulate _ (.num 2)
  intro β Δ g e j k
  exact casesTime (d.extend e) (t.extend e) j k (fun y a => Radix.key _ (CNF.lock (v (g y)) a))
    (fun i r => h e i r) (fun _ _ => .num _)
#print axioms writeFormula

end
end PriceTime
