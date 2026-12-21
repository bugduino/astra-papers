import CubicView
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i N B : α → ℕ}
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Astra.Finite.orderedLines

structure Table (Γ : Ctx α) (i : α → ℕ) : Prop extends Dimensions Γ i where
  groups : Domain Γ (fun x => Fixed.Labels (i x))
  rows : RowTime Γ (fun x => groupInts (Fixed.relabeled (Cubic.canonical (i x)).order))

theorem Table.extend {β : Type} {Δ : Ctx β} {g : β → α} (z : Table Γ i) (e : Ext Γ Δ g) :
    Table Δ (fun y => i (g y)) :=
  ⟨z.toDimensions.extend e,z.groups.extend e,by intro γ Ξ a w; exact z.rows (e.comp w)⟩

theorem Table.make (p : Fast Γ i) (s : Small Γ i) (sn : Small Γ N)
    (fit : ∀ x, 4096*M (i x) ≤ N x) : Table Γ i := by
  have sm : Small Γ (fun x => Fixed.M (i x)) :=
    sn.mono fun x => (Cubic.card _).le.trans (Cubic.resources (fit x)).1.sites
  have f := Fixed_m p s sm
  exact ⟨dims p s sn fit,f.2.1,relabeledRows (i:=i) (m:=fun x => M (i x))
    (fun x => (Fixed.whole _).trans (Cubic.card _)) p s f.2.2⟩

theorem Table.matrix (z : Table Γ i) {x : ∀ y, X (i y)}
    (u : Fast Γ (fun y => Radix.key _ (x y))) :
    RowTime Γ (fun y => Cubic.matrix (Cubic.canonical (i y)) (x y)) := by
  intro β Δ g e l hl j hj
  refine casesTime (z.groups.extend e) (z.row.extend e) l hl
    (fun y r => Cubic.matrix (Cubic.canonical (i (g y))) (x (g y)) r (j y)) ?_ ?_
  · intro r hr
    exact z.rows e r hr j hj
  · intro r hr
    refine cubeView (z.toDimensions.extend e) (x:=fun y => x (g y)) (e.fast u)
      (fun y w => @decide (w = j y) (Classical.propDecidable _)) ?_ r hr
    intro γ Ξ a w l k
    apply (k.eq (w.fast hj)).iff
    intro u; exact Fin.ext_iff.symm.trans (Iff.of_eq (@decide_eq_true_eq (l u = j (a u)) (Classical.propDecidable _))).symm

theorem Table.report (z : Table Γ i) {x : ∀ y, X (i y)} {w : ∀ y, I (i y) → Bool}
    (u : Fast Γ (fun y => Radix.key _ (x y))) (v : Fast Γ (fun y => Radix.key _ (w y)))
    (j : ∀ y, P (i y)) (h : Fast Γ (fun y => Radix.key _ (j y))) :
    Fast Γ (fun y => Radix.key _ ((((Cubic.canonical (i y)).data (x y)).report (w y)) (j y))) := by
  refine casesTime (z.groups.prod (Domain.fixed _ (Fin 15))) (z.row.prod z.d') j h
    (fun y l => Radix.key _ ((((Cubic.canonical (i y)).data (x y)).report (w y)) l)) ?_ ?_
  · intro r hr
    exact groupReport (G:=fun y => Fixed.relabeled (Cubic.canonical (i y)).order) (v:=w)
      (j:=r) z.m z.rows v hr
  · intro r hr
    have parts := Fast.parts (v:=r) hr z.d'.length
    have read : Access Γ w := by
      intro β Δ g e l hl
      have vv := Fast.entry (v:=fun y => w (g y)) (i:=l) (e.fast v) hl
        (e.fast z.m.length) (e.small z.m.bound) (.num 2)
      exact (vv.eq (.num (Radix.key _ true))).iff fun _ => (Radix.inj Bool).eq_iff
    have f := cubeView z.toDimensions (x:=x) u w read (fun y => (r y).1) parts.1
    exact f.bit (i:=fun y => (r y).2.val) parts.2 (z.d'.bound.mono fun y => (r y).2.isLt.le)

#print axioms Table.matrix
#print axioms Table.report

end
end PriceTime
