import BankRead
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed
attribute [local irreducible] Packed.U Packed.F Packed.A Packed.Q Packed.L Packed.K Packed.M Packed.D Bank.j Astra.Finite.orderedLines



theorem bankView (z : SatDim Γ i) {x : ∀ y, X (i y)}
    (u : Fast Γ (fun y => Radix.key _ (x y)))
    (w : ∀ y, I (i y) → Bool) (hw : Access Γ w)
    (r : ∀ y, Row (Q (i y)) (F (i y)) (A (i y))) (hr : Fast Γ (fun y => Radix.key _ (r y))) :
    Fast Γ (fun y => bankEntries (z.big y) (x y) (w y) (r y)) := by
  refine viewTime (k:=fun x => K (i x)) (t:=fun x => Packed.U (i x)) (b:=fun x => F (i x))
    (a:=fun x => A (i x)) (m:=fun x => M (i x)) (q:=fun x => Q (i x))
    (fun y => (Packed.canonical (z.big y)).routes (x y).1)
    (fun y => (Packed.canonical (z.big y)).c) (fun y => (Packed.canonical (z.big y)).f)
    (fun y a => (x y).2 ∘ Ternary.tap (Packed.packingBy (z.big y)) a) w r
    z.k z.t z.q.length z.a.length hw hr (bankLines z) ?_ ?_ z.b.length
  · intro β Δ g e l j hl hj
    exact bankRoute (z.extend e) (x:=fun y => x (g y)) (e.fast u) l j hl hj
  · intro β Δ g e l hl j hj
    exact bankRead (z.extend e) (x:=fun y => x (g y)) (e.fast u) l hl j hj
lemma SatDim.row (z : SatDim Γ i) :
    Domain Γ (fun y => Row (Q (i y)) (F (i y)) (A (i y))) := z.b.prod (z.q.prod z.a)
lemma bankSingle (z : SatDim Γ i) {x : ∀ y, X (i y)}
    (u : Fast Γ (fun y => Radix.key _ (x y)))
    (r : ∀ y, Row (Q (i y)) (F (i y)) (A (i y))) (hr : Fast Γ (fun y => Radix.key _ (r y)))
    (j : ∀ y, I (i y)) (hj : Fast Γ (fun y => Radix.key _ (j y))) :
    Fast Γ (fun y => bankEntries (z.big y) (x y) (fun w => @decide (w = j y) (Classical.propDecidable _)) (r y)) := by
  refine bankView z (x:=x) u (fun y w => @decide (w = j y) (Classical.propDecidable _)) ?_ r hr
  intro γ Ξ a w l k
  apply (k.eq (w.fast hj)).iff
  intro u; exact Fin.ext_iff.symm.trans
    (Iff.of_eq (@decide_eq_true_eq (l u = j (a u)) (Classical.propDecidable _))).symm

lemma bankEntry_eq {i : ℕ} (h : 2^100 ≤ i) (x : X i) (r : Row (Q i) (F i) (A i)) (j : I i) :
    bankEntries h x (fun w => @decide (w = j) (Classical.propDecidable _)) r =
      Packed.matrix (Packed.canonical h) x (.inr r) j := rfl
theorem SatDim.matrix (z : SatDim Γ i) {x : ∀ y, X (i y)}
    (u : Fast Γ (fun y => Radix.key _ (x y))) :
    RowTime Γ (fun y => Packed.matrix (Packed.canonical (z.big y)) (x y)) := by
  intro β Δ g e l hl j hj
  refine casesTime (z.groups.extend e) (z.row.extend e) l hl
    (fun y r => Packed.matrix (Packed.canonical (z.big (g y))) (x (g y)) r (j y)) ?_ ?_
  · intro r hr
    exact z.rows e r hr j hj
  · intro r hr
    apply (bankSingle (z.extend e) (x:=fun y => x (g y)) (e.fast u) r hr j hj).congr
    exact fun y => bankEntry_eq (z.big (g y)) (x (g y)) (r y) (j y)
#print axioms SatDim.matrix

end
end PriceTime
