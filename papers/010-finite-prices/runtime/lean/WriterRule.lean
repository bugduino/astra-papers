import JointPins
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 140000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed
def jointOut {i o l B : ℕ} (f : Fits Packed.constant l i) (r : Fixed.factor l*Fixed.dist o ≤ l)
    (x : Seeds i o l B) : Site l → ℤ :=
  coupledEval (joint f r x.1) (Packed.matrix (Packed.canonical f.1) x.1)
    (groupInts (Fixed.fixed o)) x.2.1 x.2.2

theorem writerRule (x : ∀ y, Seeds (i y) (o y) (l y) (B y))
    (fit : ∀ y, Fits Packed.constant (l y) (i y)) (room : ∀ y, Fixed.factor (l y)*Fixed.dist (o y) ≤ l y)
    (d : Domain Γ (fun y => Site (l y))) (h : Fast Γ (fun y => Radix.key _ (x y)))
    (c : Costs (query Γ (fun y => Site (l y))) (fun y => i y.1) (fun y => o y.1)
      (fun y => l y.1) (fun y => B y.1))
    (p : Fast Γ (fun y => Radix.key _ (pinWord (fit y) (room y) (x y)))) :
    Emits Γ (fun y => jointOut (fit y) (room y) (x y)) := by
  apply emit d
  let e := Ext.query Γ (fun y => Site (l y))
  exact combinedTime (Γ:=query Γ (fun y => Site (l y))) (i:=fun y => i y.1)
    (o:=fun y => o y.1) (l:=fun y => l y.1) (B:=fun y => B y.1)
    (x:=fun y => x y.1) (j:=fun y => y.2)
    c (e.fast (a:=fun y => Radix.key _ (x y)) h) d.input
    (e.fast (a:=fun y => Radix.key _ (pinWord (fit y) (room y) (x y))) p)

end
end PriceTime
