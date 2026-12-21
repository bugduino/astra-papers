import WriterRule
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 140000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed

abbrev SatToss := Toss seeds
abbrev satCoins := coins satIn seeds
abbrev locations (x : SatToss) := Site x.1.l
abbrev satInput := query satCoins locations

theorem satSize : Domain satCoins locations := by
  obtain ⟨hn,sn,_⟩ := pairFast SatJob.n SatJob.b
  exact ⟨hn.put Sigma.fst (fun x : SatToss => x.2.val),
    sn.put Sigma.fst (fun x : SatToss => x.2.val),fun x => Nat.succ_pos _⟩

def satOutput (x : SatToss) : locations x → ℤ :=
  jointOut x.1.fits x.1.room (satSample x)

/-- This is the remaining obligation. No other inputs are available to the program. -/
def PrefixCost : Prop := Fast satCoins (fun x =>
  Radix.key _ (pinWord x.1.fits x.1.room (satSample x)))

theorem satCosts : Costs satInput (fun x => Packed.index Packed.constant x.1.1.l)
    (fun x => Fixed.index x.1.1.l) (fun x => x.1.1.l) (fun x => x.1.1.b) := by
  let f (x : Query locations) := x.1.1
  let e := Ext.query satCoins locations
  have base : Ext satIn satCoins Sigma.fst :=
    ⟨fun h => h.put Sigma.fst (fun x : SatToss => x.2.val),
      fun h => h.put Sigma.fst (fun x : SatToss => x.2.val)⟩
  have q : Ext satIn satInput f := base.comp e
  obtain ⟨hn,sn,hb,sb⟩ := pairFast SatJob.n SatJob.b
  have hl : Fast satIn SatJob.l := ((hn.sub (.num 1)).div (.num 5)).congr
    fun x => by unfold SatJob.n; omega
  have sl : Small satIn SatJob.l := sn.mono fun x => by unfold SatJob.n; omega
  exact costs (Γ:=satInput) (i:=fun x => Packed.index Packed.constant (f x).l)
    (o:=fun x => Fixed.index (f x).l) (l:=fun x => (f x).l) (B:=fun x => (f x).b)
    (q.fast (hl.sat sl Packed.constant)) (q.small (sl.sat _)) (q.fast (hl.depth sl))
    (q.small sl.depth) (q.fast hl) (q.small sl) (q.fast hb) (q.small sb)
    (fun x => (f x).fits) (fun x => (f x).room)

theorem satWriter (prefixCost : PrefixCost) : Emits satCoins satOutput := by
  exact writerRule (Γ:=satCoins) (i:=fun x => Packed.index Packed.constant x.1.l)
    (o:=fun x => Fixed.index x.1.l) (l:=fun x => x.1.l) (B:=fun x => x.1.b)
    satSample (fun x => x.1.fits) (fun x => x.1.room) satSize satKey satCosts prefixCost

theorem conditionalSatLaw (prefixCost : PrefixCost) :
    ∃ w : Writer, (∀ x : SatToss, w.len.run [x.2.val,x.1.n,x.1.b] = x.1.n) ∧
      (∀ (x : SatToss) (h : x.1.n ≤ x.1.b) (j : locations x),
        w.run [x.2.val,x.1.n,x.1.b] j.val = Packed.generate x.1.fits x.1.room h x.2 j ∧
        (w.run [x.2.val,x.1.n,x.1.b] j.val : ℝ) = Packed.draw x.1.fits x.1.room h x.2 j) ∧
      ∃ p, Poly p ∧ ∀ x : SatToss, w.cost [x.2.val,x.1.n,x.1.b] ≤ p (x.1.n + x.1.b) := by
  obtain ⟨w,hw,hv,ht⟩ := satWriter prefixCost
  refine ⟨w,hw,?_,ht⟩
  intro x h j
  exact ⟨hv x j,(congrArg (fun z : ℤ => (z:ℝ)) (hv x j)).trans
    (Packed.generate_eq x.1.fits x.1.room h x.2 j)⟩

#print axioms conditionalSatLaw

end
end PriceTime
