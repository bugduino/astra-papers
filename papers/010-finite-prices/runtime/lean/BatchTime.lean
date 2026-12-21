import Cascade
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
variable {β : Type} {Δ : Ctx β} {g : β → α}
 {I J K L : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (J x)] [∀ x, Radix (K x)] [∀ x, Radix (L x)]
 {n m : α → ℕ}
open Astra.Build

variable {X : α → Type} {f : ∀ x,X x → Build.BitVec (I x)}
 {b : ∀ x,X x → Build.BitVec (J x)} {c : ∀ x,X x → Build.BitVec (K x)}
 {v : ∀ x,Block (f x) (b x) (n x)}

lemma MapT.enum [∀ x,Fintype (I x)] :
    MapT Γ (fun x => Radix.enum (I x)) := fun _ _ _ _ _ t => t
lemma MapT.unenum [∀ x,Fintype (I x)] :
    MapT Γ (fun x => (Radix.enum (I x)).symm) :=
  fun _ _ _ _ _ t => t.congr fun _ => (congrArg Fin.val
    ((Radix.enum _).apply_symm_apply _)).symm
lemma MapT.fixed {U V : Type} [Radix U] [Radix V] (f : U → V) :
    MapT Γ (fun _ => f) := fun _ _ _ _ i h => fixedMap f (a:=i) h

namespace Wired
lemma weaken (p : Wired Γ v) (d : Fit Γ I) (hn : Fit Γ (fun x => Fin (n x)))
    (hm : Fit Γ (fun x => Fin (m x))) {w : ∀ x, n x ≤ m x} :
    Wired Γ (fun x => (v x).weaken (w x)) := by
  let a := fun x => Sum.map (@id (I x)) (Fin.castLE (w x))
  have h : MapT Γ a := MapT.map d d MapT.idn (fun _ _ _ _ _ k => k)
  have link := renamed (q:=fun x => (v x).clauses) (d.sum hn) (d.sum hm) h p.gate
  refine ⟨h.comp p.read,?_⟩
  intro β Δ g e i k
  have t := Fast.parts (v:=i) k (.num _)
  let P (y : β) := (i y).1.val < n (g y)
  have test : Test Δ P := t.1.lt (e.fast hn.len)
  apply test.branch
  · let z (y : Subtype P) : Fin (n (g y.val)) × Fin 3 := (⟨_,y.property⟩,(i y.val).2)
    have r := Ext.only Δ P
    apply (link (e.comp r) z (r.fast k)).congr
    intro y
    simp only [gates,Block.weaken,dif_pos (show (i y.val).1.val < _ from y.property)]
    rfl
  · let Q := fun y => ¬ P y
    have r := Ext.only Δ Q
    have s := fixedMap (fun j : Fin 3 => decide (j.val = 0)) (a:=fun y => (i y).2) t.2
    have u := (MapT.right (J:=fun x => Fin (m x)) d) e (fun y => (i y).1) t.1
    have a1 := combine (a:=fun y => decide ((i y).2.val = 0))
      (b:=fun y => (Sum.inr (i y).1 : I (g y) ⊕ Fin _)) s u (e.fast (d.sum hm).len)
    apply (r.fast a1).congr
    intro y
    simp only [gates,Block.weaken,dif_neg (show ¬(i y.val).1.val < _ from y.property)]

lemma batch [∀ x,Fintype (K x)] {t : ∀ x,K x → X x → Build.BitVec (J x)}
    {u : ∀ x,∀ j : K x,Block (f x) (t x j) (n x)}
    (d : Fit Γ I) (s : Fit Γ J) (l : Fit Γ K) (hn : Fit Γ (fun x => Fin (n x)))
    (h : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y, K (g y),
      KeyT Δ i → Wired Δ (fun y => u (g y) (i y))) :
    Wired Γ (fun x => Block.batch (Radix.enum _) (u x)) := by
  let a (x) := (Equiv.prodCongr (Radix.enum (K x)) (Equiv.refl (Fin (n x)))).trans finProdFinEquiv
  let L (x) (i : K x) := Sum.map (@id (I x)) (fun j => a x (i,j))
  have link {β : Type} {Δ : Ctx β} {g : β → α} (e : Ext Γ Δ g) (i : ∀ y, K (g y))
      (hi : KeyT Δ i) : MapT Δ (fun y => L (g y) (i y)) := by
    apply MapT.map (d.extn e) (d.extn e) MapT.idn
    intro γ Ξ r f j hj
    exact hj.add ((f.fast (e.fast hn.len)).mul (f.fast hi))
  have dm : Fit Γ (fun x => Fin (Fintype.card (K x)*n x)) :=
    ⟨l.card.mul hn.len,(l.bd.mul hn.bd).mono fun x => by
      change Fintype.card _ * n x ≤ Radix.size (K x) * n x
      rw [rsize]⟩
  constructor
  · intro β Δ g e i k
    have t := Fast.parts (v:=i) k (e.fast s.len)
    exact (link e (fun y => (i y).1) t.1).use _
      ((h e (fun y => (i y).1) t.1).read.use (fun y => (i y).2) t.2)
  · intro β Δ g e i k
    have t := Fast.parts (v:=i) k (.num _)
    let r := fun y => (a (g y)).symm (i y).1
    have eq (y : β) : (i y).1.val = Radix.key _ (r y) := by
      exact (congrArg Fin.val ((a (g y)).apply_symm_apply (i y).1)).symm
    have z := Fast.parts (v:=r) (t.1.congr eq) (e.fast hn.len)
    let j := fun y => (r y).1
    have p := h e j z.1
    have ren := renamed (q:=fun y => (u (g y) (j y)).clauses) ((d.sum hn).extn e)
      ((d.sum dm).extn e) (link e j z.1) p.gate
    exact ren.use (fun y => ((r y).2,(i y).2)) (combine (a:=fun y => (r y).2)
      (b:=fun y => (i y).2) z.2 t.2 (.num _))
end Wired

end
end PriceTime
