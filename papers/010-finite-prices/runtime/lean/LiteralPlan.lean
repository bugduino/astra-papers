import JointFormula
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 120000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed

lemma fixedCountFast (p : Fast Γ o) (s : Small Γ o) :
    Fast Γ (fun x => Fixed.count (o x)) := by
  apply (((p.labels s).mul (.num groupCost)).add
    ((Fast.num (450*2^123)).mul (p.dist s))).congr
  intro x; unfold Fixed.count; rw [Fixed.amount]; rfl

lemma countPos (i o : ℕ) : 0 < Pins.count i o := by
  rw [Pins.number, Fixed.count, Fixed.amount]
  exact Nat.add_pos_right _ (Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 450)
    (Nat.two_pow_pos _)) (Fixed.pos o)))

def LiteralCost := Literals satCoins (fun y => Pins.packet y.1.fits y.1.room (satSample y))
theorem prefixFromLiterals (u : LiteralCost) : PrefixCost := by
  obtain ⟨hn,sn,_⟩ := pairFast SatJob.n SatJob.b
  have hl : Fast satIn SatJob.l := ((hn.sub (.num 1)).div (.num 5)).congr
    fun x => by unfold SatJob.n; omega
  have sl : Small satIn SatJob.l := sn.mono fun x => by unfold SatJob.n; omega
  have c := ((hl.sat sl Packed.constant).cost (sl.sat _) Packed.constant).add
    (fixedCountFast (hl.depth sl) sl.depth)
  let d : Domain satCoins (fun y => Fin y.1.l) :=
    ⟨hl.put Sigma.fst (fun x : SatToss => x.2.val),
      sl.put Sigma.fst (fun x : SatToss => x.2.val), fun y => y.1.fits.2.1⟩
  let size (y : SatToss) := Pins.count (Packed.index Packed.constant y.1.l) (Fixed.index y.1.l)
  have f (y : SatToss) : CNF.need y.1.l (size y) ≤ y.1.l := Pins.room y.1.fits y.1.room
  have t : Domain satCoins (fun y => Fin (size y)) :=
    ⟨(c.put Sigma.fst (fun x : SatToss => x.2.val)).congr fun y => (Pins.number _ _).symm,
      d.bound.mono fun y => CNF.clauses_fit (f y),fun _ => countPos _ _⟩
  let F (y : SatToss) := Pins.packet y.1.fits y.1.room (satSample y)
  have b := writeFormula (F:=F) d t f u
  unfold PrefixCost
  exact (lockTime (v:=fun y => CNF.encode (F y) le_rfl (f y)) d b).congr
    (fun y => congrArg (Radix.key _) (Pins.identical y.1.fits y.1.room (satSample y)))

theorem satFromLiterals (u : LiteralCost) : Emits satCoins satOutput :=
  satWriter (prefixFromLiterals u)
#print axioms satFromLiterals

end
end PriceTime
