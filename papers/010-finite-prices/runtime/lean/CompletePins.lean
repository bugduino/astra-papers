import SeedWires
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

theorem Costs.literals (z : Costs Γ i o l B) (p : FinT Γ i) (h : KeyT Γ x) :
    Literals Γ (fun y => Pins.packet (z.fit y) (z.room y) (x y)) := by
  have m := Fixed_m z.fp z.sp z.sm
  exact wiredFormula (z.tree p (a:=fun y => (x y).1) (z.split (x:=x) h).1)
    (z.dims.m.fit.sum m.1.fit) (z.wires p) (Fit.fin z.fl z.sl)
    (fun y => Pins.space (z.fit y) (z.room y)) (z.fieldTime p (x:=x) h)
theorem literalCost : LiteralCost := by
  have e : Ext satIn satCoins Sigma.fst :=
    ⟨fun h => h.put Sigma.fst (fun x : SatToss => x.2.val),
      fun h => h.put Sigma.fst (fun x : SatToss => x.2.val)⟩
  obtain ⟨hn,sn,hb,sb⟩ := pairFast SatJob.n SatJob.b
  have hl : Fast satIn SatJob.l := ((hn.sub (.num 1)).div (.num 5)).congr
    fun x => by unfold SatJob.n; omega
  have sl : Small satIn SatJob.l := sn.mono fun x => by unfold SatJob.n; omega
  let z := costs (Γ:=satCoins) (i:=fun x => Packed.index Packed.constant x.1.l)
    (o:=fun x => Fixed.index x.1.l) (l:=fun x => x.1.l) (B:=fun x => x.1.b)
    (e.fast (hl.sat sl Packed.constant)) (e.small (sl.sat _)) (e.fast (hl.depth sl))
    (e.small sl.depth) (e.fast hl) (e.small sl) (e.fast hb) (e.small sb)
    (fun x => x.1.fits) (fun x => x.1.room)
  exact z.literals (x:=satSample) (Fit.fin (e.fast (hl.sat sl _)) (e.small (sl.sat _))) satKey

theorem prefixCost : PrefixCost := prefixFromLiterals literalCost
theorem satLaw :
    ∃ w : Writer, (∀ x : SatToss, w.len.run [x.2.val,x.1.n,x.1.b] = x.1.n) ∧
      (∀ (x : SatToss) (h : x.1.n ≤ x.1.b) (j : locations x),
        w.run [x.2.val,x.1.n,x.1.b] j.val = Packed.generate x.1.fits x.1.room h x.2 j ∧
        (w.run [x.2.val,x.1.n,x.1.b] j.val : ℝ) = Packed.draw x.1.fits x.1.room h x.2 j) ∧
      ∃ p, Poly p ∧ ∀ x : SatToss, w.cost [x.2.val,x.1.n,x.1.b] ≤ p (x.1.n + x.1.b) :=
  conditionalSatLaw prefixCost
#print axioms literalCost
#print axioms satLaw

end
end PriceTime
