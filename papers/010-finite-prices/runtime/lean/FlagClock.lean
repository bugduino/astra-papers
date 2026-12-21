import ClauseClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {m n a b l : α → ℕ}

open Astra.CNF

theorem parseTime {w : ∀ x, Bits (l x)} {v : ∀ x, Bits (4*l x)}
    (d : Domain Γ (fun x => Fin (l x))) (h : Read Γ w) (r : Read Γ v) :
    Test Γ (fun x => parse (w x) (v x)) := by
  let c (x : α) := (headOf (w x)).2.val
  let a (x : α) := front (l x) + (headOf (w x)).1.val
  have p := headTime (w:=w) d h
  have hc : Fast Γ c := p.2
  have ha : Fast Γ a := (d.width.length.add d.width.length).add p.1
  have dom : Domain Γ (fun x => Fin (c x+1)) :=
    ⟨hc.add (.num 1),d.twoWidth.bound.mono fun x => (headOf (w x)).2.isLt,
      fun x => Nat.succ_pos _⟩
  apply Test.and
  · exact (ha.add (hc.mul d.stride)).le d.length
  have hh : Test Γ (fun x => ∀ j : Fin (c x+1), j.val < c x → checkAt (w x) (v x) (a x) j) := by
    apply allFin dom
    intro β Δ g e j k
    exact (k.lt (e.fast hc)).imp (atTime (w:=fun y => w (g y)) (v:=fun y => v (g y))
      (d.extend e) (h.extend e) (r.extend e) (e.fast ha) j k)
  exact hh.iff fun x => bodyPlus (w x) (v x) (a x) (c x)

theorem flagTime {v : ∀ x, Bits (m x)}
    (d : Domain Γ (fun x => Fin (l x))) (dm : Domain Γ (fun x => Fin (m x)))
    (f : ∀ x, 5*l x+1 ≤ m x) (r : Read Γ v) :
    Test Γ (fun x => flagTest (f x) (v x)) := by
  have k := (Fast.num 5).mul d.length
  have nil : Test Γ (fun x => ∀ i, v x i = false) := by
    apply allFin dm
    intro β Δ g e j hj
    exact ((r e j hj).eq (.num (Radix.key _ false))).iff fun _ => (Radix.inj Bool).eq_iff
  unfold flagTest
  apply Test.or (nil.iff (fun _ => funext_iff.symm))
  apply Test.and
  · have e : Ext Γ Γ id := ⟨fun x => x,fun x => x⟩
    exact ((r e (fun x => CNF.pins (f x) (.inr 0)) k).eq (.num (Radix.key _ true))).iff
      fun _ => (Radix.inj Bool).eq_iff
  apply Test.and
  · apply allFin dm
    intro β Δ g e j hj
    exact ((e.fast k).lt hj).imp (((r e j hj).eq (.num (Radix.key _ false))).iff
      fun _ => (Radix.inj Bool).eq_iff)
  apply parseTime d
  · intro β Δ g e i hi
    exact r e (fun y => CNF.pins (f (g y)) (.inl (i y))) hi
  · intro β Δ g e i hi
    exact r e (fun y => assignment (f (g y)) (i y)) ((e.fast d.length).add hi)
#print axioms flagTime

end
end PriceTime
