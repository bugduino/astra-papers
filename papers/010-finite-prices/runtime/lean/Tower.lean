import Rotation
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {α : Type} {Γ : Ctx α} {n : α → ℕ}
abbrev Space (j : ℕ) := Node j × (Port × Port)
lemma nodeSize (i : ℕ) : Radix.size (Node i) = 2^(84*i) := (rsize _).trans (node_card i)
lemma nodes (u : Fast Γ n) (s : Small Γ n) (b : Small Γ (fun x => 2^(84*n x))) :
    Domain Γ (fun x => Node (n x)) := by
  constructor
  · exact ((Fast.num 2).power ((Fast.num 84).mul u) ((Small.num 84).mul s)).congr
      fun _ => (nodeSize _).symm
  · exact b.mono fun _ => (nodeSize _).le
  · intro x; rw [nodeSize]; exact Nat.two_pow_pos _

lemma nextBase (u : Fast Γ n) (s : Small Γ n) (d : Domain Γ (fun x => Space (n x)))
    (f : Fast Γ (fun x => Radix.key _ (fun z => base (n x) z))) :
    Fast Γ (fun x => Radix.key _ (fun z => base (n x + 1) z)) := by
  have b : Small Γ (fun x => 2^(84*n x)) := by
    apply d.bound.mono
    intro x; rw [←nodeSize,prodSize]
    exact Nat.le_mul_of_pos_right _ ((Domain.fixed Γ (Port × Port)).pos x)
  have dn := nodes u s b
  have ds := nodes (u.add (.num 1)) (s.add (.num 1))
    ((b.mul (.num (2^84))).mono fun x => by rw [Nat.mul_succ,pow_add])
  have t : Rot Γ (fun x => base (n x)) := Rot.lookup d f
  have w : Rot Γ (fun x => zigStep (base (n x)) smallWalk frame) :=
    ((t.chain t).rename frame).zig smallWalk
  apply Rot.table _ (ds.prod (Domain.fixed Γ (Port × Port)))
  intro β Δ g e i p a c
  have r := unfoldArray (x:=i) a (e.fast dn.length)
  let m := fun y => split (Cube 84) (n (g y)) (i y)
  have k := combine (a:=fun y => (m y).1) (b:=fun y => (m y).2) r.1 r.2 (.num _)
  have v := w e m p k c
  let z := fun y => (zigStep (base (n (g y))) smallWalk frame (m y,p y)).1
  have y := Fast.parts (v:=z) v.1 (.num _)
  have l := foldArray (x:=fun w => (z w).1) (y:=fun w => (z w).2) y.1 y.2 (e.fast dn.length)
  exact ⟨l,v.2⟩

theorem towerTime (u : Fast Γ n) (s : Small Γ n) (b : Small Γ (fun x => 2^(84*n x))) :
    Rot Γ (fun x => long (n x)) := by
  have bs : Small (push Γ n) (fun z => 2^(84*z.2.val)) := by
    apply (b.lift _).mono
    intro z; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ z.2.isLt))
  have d := (nodes (Fast.counter s) s.counter bs).prod (Domain.fixed _ (Port × Port))
  have tc := Fast.memo Space (fun j => fun z => base j z) u s d
    (by intro β Δ j a b m t; exact nextBase a b m t)
  have r : Rot Γ (fun x => base (n x)) :=
    Rot.lookup ((nodes u s b).prod (Domain.fixed _ (Port × Port))) tc
  exact r.power 40
#print axioms towerTime
end
end PriceTime
