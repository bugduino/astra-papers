import BankLines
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


def bankEntries {i : ℕ} (hi : 2^100 ≤ i) (x : X i) (w : I i → Bool) (u : Row (Q i) (F i) (A i)) :=
  let s := Packed.canonical hi
  viewSum (s.routes x.1) (s.batch x).data w u

lemma bankRead (z : SatDim Γ i) {x : ∀ y, X (i y)}
    (u : Fast Γ (fun y => Radix.key _ (x y)))
    (l : ∀ y, Fin (Q (i y))) (hl : Fast Γ (fun y => (l y).val))
    (j : ∀ y, Addresses (K (i y)) (F (i y)) (A (i y))) (hj : Fast Γ (fun y => Radix.key _ (j y))) :
    Fast Γ (fun y => ((x y).2 (Ternary.tap (Packed.packingBy (z.big y)) (l y) (j y))).val) := by
  have da := z.b.prod z.trits
  have hw := (z.halves (x:=x) u).2
  exact Fast.entry (A:=fun y => Packed.Address (i y)) (B:=fun y => Fin (Packed.U (i y)^100))
    (v:=fun y => (x y).2) (i:=fun y => Ternary.tap (Packed.packingBy (z.big y)) (l y) (j y))
    hw (tapTime z l hl j hj) da.length da.bound (z.t.length.pow 100)

lemma bankRoute (z : SatDim Γ i) {x : ∀ y, X (i y)}
    (u : Fast Γ (fun y => Radix.key _ (x y)))
    (l : ∀ y, Fin (Q (i y))) (j : ∀ y, Fin (Packed.U (i y)))
    (hl : Fast Γ (fun y => (l y).val)) (hj : Fast Γ (fun y => (j y).val)) :
    Fast Γ (fun y => ((Packed.canonical (z.big y)).routes (x y).1 (l y) (j y)).val) := by
  exact routes (r:=fun y => E (i y)) (x:=fun y => (x y).1)
    (m:=fun x => M (i x)) (q:=fun x => Q (i x)) (t:=fun x => Packed.U (i x))
    (d:=fun x => D (i x)) (l:=fun x => L (i x))
    (fun y => z.t.pos y) (fun y => (Packed.scale (z.big y)).slots)
    (fun y => (Packed.scale (z.big y)).pad) z.m z.d z.label z.t.length (z.halves (x:=x) u).1
    l j hl hj z.q.bound

end
end PriceTime
