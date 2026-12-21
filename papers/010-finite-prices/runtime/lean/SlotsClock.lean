import AddressBits
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {l k h a n : α → ℕ}
open Astra.Cert Astra.Cert.Ternary

attribute [local instance] masks
lemma digitTime {S : ∀ x, Finset (Fin (n x))} (v : LiveSet Γ S)
    (d : Domain Γ (fun x => Fin (n x))) (u : Fast Γ a)
    (j : ∀ x, Fin (n x)) (k : Fast Γ (fun x => (j x).val)) :
    Fast Γ (fun x => ternaryDigit (S x) (a x) (j x)) := by
  have x := (v.count d).sub ((v.rank (i:=j) d k).add (.num 1))
  have s : Small Γ (fun y => (S y).card) :=
    d.bound.mono fun y => (card_le_univ _).trans (Fintype.card_fin _).le
  exact (u.div ((Fast.num 3).power x (s.mono fun _ => Nat.sub_le ..))).mod (.num 3)

theorem masksTime (p : ∀ x, Ternary.Packing (l x) (k x) (a x) (2*h x))
    (ok : ∀ x, Placed (p x)) (i : ∀ x, Fin (l x)) (u : Fast Γ (fun x => (i x).val))
    (d : Domain Γ (fun x => Fin (2*h x))) (s : Small Γ (fun x => 2^(2*h x)))
    (f : Fast Γ h) : LiveSet Γ (fun x => (p x).S (i x)) := by
  apply maskLive d
  apply (maskPool d f).inverse (maskDomain d s) _ (fun x => (ok x).mem (i x))
  exact u.congr fun x => ((ok x).rank (i x)).symm

theorem slotTime (p : ∀ x, Ternary.Packing (l x) (k x) (a x) (2*h x))
    (ok : ∀ x, Placed (p x)) (i : ∀ x, Fin (l x)) (u : Fast Γ (fun x => (i x).val))
    (d : Domain Γ (fun x => Fin (2*h x))) (s : Small Γ (fun x => 2^(2*h x)))
    (f : Fast Γ h) (j : ∀ x, Fin (2*k x)) (v : ∀ x, Fin (a x))
    (hj : Fast Γ (fun x => (j x).val)) (hv : Fast Γ (fun x => (v x).val)) :
    Fast Γ (fun x => Radix.key _ ((p x).slot (i x) (j x,v x))) := by
  have a := masksTime p ok i u d s f
  have b : LiveSet Γ (fun x => ((p x).S (i x))ᶜ) := by
    intro β Δ g e r k
    exact (a e r k).not.iff fun _ => mem_compl.symm
  apply d.tabulate _ (.num 3)
  intro β Δ g e r k
  have m := digitTime (a.extend e) (d.extend e) (e.fast hj) r k
  have n := digitTime (b.extend e) (d.extend e) (e.fast hv) r k
  apply ((a e r k).select m n).congr
  intro x
  exact (by
    by_cases q : r x ∈ (p (g x)).S (i (g x)) <;>
      simpa only [q,if_false,if_true] using
        (ok (g x)).read (i (g x)) (j (g x)) (v (g x)) (r x))

#print axioms slotTime

end
end PriceTime
