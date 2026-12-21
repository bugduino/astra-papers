import Parameters
import Counts

namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048
variable {α : Type} {Γ : Ctx α} {i o N L B t : α → ℕ}

lemma Fast.fCount (u : Fast Γ i) (s : Small Γ i) (ht : Fast Γ t) (st : Small Γ t)
    (m : Small Γ (fun x => Fixed.M (i x))) :
    Fast Γ (fun x => PriceTime.fCount (i x) (t x)) := by
  have v := u.dist s
  have h : Fast Γ (fun x => Fixed.M (i x)) := (Fast.num (2^134)).mul v
  have d : Fast Γ (fun x => Fixed.d (i x)) := (Fast.num (2^131)).mul v
  have r : Small Γ (fun x => Fintype.card (Fixed.Labels (i x))) := by
    apply m.mono
    intro x; rw [Fixed.number]; unfold Fixed.M; omega
  unfold PriceTime.fCount
  exact h.raw (u.labels s) ht d m r st (m.mono fun _ => Fixed.step_bound _)

lemma Fast.cCount (u : Fast Γ i) (s : Small Γ i)
    (n : Fast Γ N) (sn : Small Γ N) (b : Fast Γ B) (sb : Small Γ B)
    (fit : ∀ x, 4096*Cubic.M (i x) ≤ N x) :
    Fast Γ (fun x => PriceTime.cCount (i x) (N x) (B x)) := by
  have m : Small Γ (fun x => Cubic.M (i x)) := sn.mono fun x => (Cubic.resources (fit x)).1.sites
  have d : Fast Γ (fun x => Cubic.steps (i x)) := (Fast.num (2^597)).mul ((u.cSize s).pow 3)
  have st : Small Γ (fun x => Cubic.steps (i x)) := by
    apply m.mono
    intro x; unfold Cubic.M Cubic.steps; omega
  unfold PriceTime.cCount
  exact (u.cHeader s sn fit).mul ((u.tableSize s).raw (u.cD s) (n.tw' b) d
    m (m.mono fun _ => Cubic.rows _) (sn.tw' sb) st)

lemma Fast.pCount (u : Fast Γ i) (s : Small Γ i) (v : Fast Γ o) (r : Small Γ o)
    (l : Fast Γ L) (sl : Small Γ L) (b : Fast Γ B) (sb : Small Γ B)
    (fit : ∀ x, Packed.Fits Packed.constant (L x) (i x))
    (depth : ∀ x, Fixed.factor (L x)*Fixed.dist (o x) ≤ L x) :
    Fast Γ (fun x => PriceTime.pCount (i x) (o x) (L x) (B x)) := by
  have m : Small Γ (fun x => Packed.M (i x)) :=
    ((Small.num 2).mul sl).mono fun x => (Packed.run_scale (fit x)).2.2.2.2.2.2
  have d : Fast Γ (fun x => Packed.steps (i x)) := (u.satSize s).div (.num 8)
  have t := (((Fast.num 5).mul l).add (.num 1)).tw' b
  have st := (((Small.num 5).mul sl).add (.num 1)).tw' sb
  have left := (u.satSize s).raw (u.pD s) t d m
    (m.mono fun x => Packed.rows (fit x).1) st (m.mono fun _ => Nat.div_le_self ..)
  have right := v.fCount r t st (sl.mono fun x => (Fixed.budget (depth x)).1)
  unfold PriceTime.pCount
  exact (u.pHeader s sl fit).mul (left.mul right)

#print axioms Fast.fCount
#print axioms Fast.cCount
#print axioms Fast.pCount
end
end PriceTime
