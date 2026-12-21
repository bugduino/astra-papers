import WiredGroups
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
open Astra.Cert Astra.Finite.Packed
variable {i o l B : α → ℕ} {x : ∀ y, Seeds (i y) (o y) (l y) (B y)}
attribute [local irreducible] Packed.U Packed.F Packed.A Packed.Q Packed.L Packed.K Packed.M Packed.D Bank.j Astra.Finite.orderedLines

namespace Costs
lemma exponent (z : Costs Γ i o l B) : Small Γ (fun y => 512^(200*i y)) :=
  (((Small.num 2).mul z.sl).pow 2).mono fun y => (Packed.run_scale (z.fit y)).2.2.2.1
lemma wd (p : FinT Γ i) : FinT Γ (fun y => Bank.W Packed.constant (i y)) :=
  (Fit.fixed (Fin (2^22+200*Packed.constant))).times p
lemma depth (p : FinT Γ i) : FinT Γ (fun y => 200*i y) :=
  (Fit.fixed (Fin 200)).times p
lemma tableSize (z : Costs Γ i o l B) (p : FinT Γ i) :
    FinT Γ (fun y => Ternary.batchCost (Q (i y)) (K (i y)) (Packed.U (i y)) (F (i y))
      (2*Bank.j (i y)) (200*i y) (Bank.W Packed.constant (i y))) :=
  tableFit z.dims.q.fit z.dims.k.fit z.dims.t.fit z.dims.b.fit (wd p) (depth p)
    z.exponent z.dims.mask.fit z.dims.span
lemma wires (z : Costs Γ i o l B) (p : FinT Γ i) :
    FinT Γ (fun y => Pins.wires (i y) (o y)) :=
  ((groupsFit z.dims.groups.fit).plus (z.tableSize p)).plus
    (groupsFit (Fixed_m z.fp z.sp z.sm).2.1.fit)

theorem tableGeneral (z : Costs Γ i o l B) (p : FinT Γ i) {a : ∀ y, X (i y)}
    (h : KeyT Γ a) (c : ∀ y,Setup (i y)) (ok : ∀ y, Placed (c y).packed)
    (v : Lines Γ (fun y => (c y).c) (fun y => (c y).f))
    (route : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ j : ∀ y, Fin (Q (i (g y))),
      KeyT Δ j → MapT Δ (fun y => (c (g y)).routes (a (g y)).1 (j y))) :
    Wired Γ (fun y => Build.table ((c y).routes (a y).1)
      ((c y).batch (a y)) (Bank.W Packed.constant (i y))
      (caps (z.dims.big y) Packed.fixed).1 (caps (z.dims.big y) Packed.fixed).2.1) := by
  let d := z.dims
  apply wiredTable d.m.fit d.q.fit d.k.fit d.t.fit d.b.fit d.a.fit (wd p) (depth p)
    z.exponent d.mask d.span d.j
  · exact ok
  · exact v
  · exact route
  · intro β Δ g e j k
    let da := d.b.prod d.trits
    exact Fast.entry (A:=fun y => Packed.Address (i (g y))) (B:=fun y => Fin (Packed.U (i (g y))^100))
      (v:=fun y => (a (g y)).2) (i:=j) (e.fast (d.halves (x:=a) h).2)
      k (e.fast da.length) (e.small da.bound) (e.fast (d.t.length.pow 100))
lemma canPack {i : ℕ} (u : 2^100 ≤ i) : Placed (Packed.canonical u).packed :=
  packOrder u

lemma fromFast {m q n : α → ℕ} (f : ∀ x,Fin (q x) → Fin (n x) → Fin (m x))
    (h : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ j : ∀ y,Fin (q (g y)),
      ∀ a : ∀ y,Fin (n (g y)), Fast Δ (fun y => (j y).val) →
      Fast Δ (fun y => (a y).val) → Fast Δ (fun y => (f (g y) (j y) (a y)).val)) :
    ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ j : ∀ y, Fin (q (g y)),
      KeyT Δ j → MapT Δ (fun y => f (g y) (j y)) := by
  intro β Δ g e j k γ Ξ r b u t
  exact h (e.comp b) (fun y => j (r y)) u (b.fast k) t

theorem readyRoute (z : Costs Γ i o l B) (_p : FinT Γ i) {a : ∀ y, X (i y)}
    (h : KeyT Γ a) :
    ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ j : ∀ y, Fin (Q (i (g y))),
      KeyT Δ j → MapT Δ (fun y => (Packed.canonical (z.dims.big (g y))).routes (a (g y)).1 (j y)) := by
  refine fromFast (m:=fun x => M (i x)) (q:=fun x => Q (i x)) (n:=fun x => Packed.U (i x))
    (fun y => (Packed.canonical (z.dims.big y)).routes (a y).1) ?_
  intro β Δ g e j u k t
  exact bankRoute (z.dims.extend e) (x:=fun y => a (g y)) (e.fast h) j u k t
theorem table (z : Costs Γ i o l B) (p : FinT Γ i) {a : ∀ y, X (i y)}
    (h : KeyT Γ a) :
    Wired Γ (fun y => Build.table ((Packed.canonical (z.dims.big y)).routes (a y).1)
      ((Packed.canonical (z.dims.big y)).batch (a y)) (Bank.W Packed.constant (i y))
      (caps (z.dims.big y) Packed.fixed).1 (caps (z.dims.big y) Packed.fixed).2.1) := by
  refine tableGeneral z p (a:=a) h (fun y => Packed.canonical (z.dims.big y))
    (fun y => canPack (z.dims.big y)) (bankLines z.dims) (readyRoute z p (a:=a) h)
theorem tree (z : Costs Γ i o l B) (p : FinT Γ i) {a : ∀ y, X (i y)} (h : KeyT Γ a) :
    Wired Γ (fun y => Packed.tree (Packed.canonical (z.dims.big y)) Packed.fixed (o y) (a y)) := by
  let d := z.dims
  have m := Fixed_m z.fp z.sp z.sm
  have q : RowTime Γ (fun y => groupInts (Fixed.fixed (o y))) := by
    intro β Δ g e; exact fixedRows z.fp z.sp m.2.2 e
  have r := ((d.groups.fit.prod (.fixed (Fin 15))).sum (d.row.fit.prod (wd p)))
  unfold Packed.tree
  apply wiredPair _ _ d.m.fit r m.1.fit ((groupsFit d.groups.fit).plus (z.tableSize p))
    (groupsFit m.2.1.fit)
  · unfold Build.bank
    exact (wiredGroups d.m d.groups.fit d.rows _).join (z.table p h) d.m.fit
      (d.groups.fit.prod (.fixed _)) (groupsFit d.groups.fit) (z.tableSize p)
  · exact wiredGroups m.1 m.2.1.fit q _
end Costs

end
end PriceTime
