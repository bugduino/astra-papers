import TableClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {α β : Type} {Γ : Ctx α} {Δ : Ctx β} {g : β → α}
  {A B : α → Type} [∀ x, Radix (A x)] [∀ x, Radix (B x)] {n : α → ℕ}

theorem Domain.prod (a : Domain Γ A) (b : Domain Γ B) :
    Domain Γ (fun x => A x × B x) :=
  ⟨a.length.mul b.length,a.bound.mul b.bound,fun _ => Nat.mul_pos (a.pos _) (b.pos _)⟩
theorem Domain.fixed (Γ : Ctx α) (Y : Type) [Radix Y] [Nonempty Y] :
    Domain Γ (fun _ => Y) :=
  ⟨.num _,.num _,fun _ => Nat.zero_lt_of_lt ((@Radix.code Y _ (Classical.arbitrary Y)).isLt)⟩

lemma Domain.store (d : Domain Γ A) (v : ∀ x, A x → A x) :
    Small Γ (fun x => width (Radix.key _ (v x))) := by
  have a := (d.length.power d.length d.bound).bits
  apply a.mono
  intro x; unfold width
  apply Nat.succ_le_succ
  apply Nat.log_mono_right
  have h := lt_of_lt_of_eq ((@Radix.code _ _ (v x)).isLt) (arrSize (A x) (A x))
  exact h.le

lemma Fast.memo (U : ℕ → Type) [∀ i, Radix (U i)] [∀ i, Fintype (U i)]
    (v : ∀ i, U i → U i)
    (u : Fast Γ n) (s : Small Γ n)
    (d : Domain (push Γ n) (fun z => U z.2.val))
    (step : ∀ {β : Type} {Δ : Ctx β} {j : β → ℕ},
      Fast Δ j → Small Δ j → Domain Δ (fun y => U (j y)) →
      Fast Δ (fun y => Radix.key _ (v (j y))) →
      Fast Δ (fun y => Radix.key _ (v (j y + 1)))) :
    Fast Γ (fun x => Radix.key _ (v (n x))) := by
  let f (_ : α) (j : ℕ) := Radix.key _ (v j)
  have sw := d.store fun z => v z.2.val
  refine u.loop s f (.num _) sw ?_
  let Δ := state Γ n f
  have w : Ext (push Γ n) Δ id :=
    ⟨fun h => Fast.put h id (fun z => f z.1 z.2.val),fun h => h⟩
  have ht : Fast Δ (fun z => f z.1 z.2.val) := Fast.arg 0 (fun _ => rfl) sw
  exact step (w.fast (.counter s)) (w.small s.counter) (d.extend w) ht

lemma headTail {P : Type} [b : Radix P] (n : ℕ) (u : Fin (n+1) → P) :
    Radix.key _ u = Radix.key _ (split P n u).1 + Radix.size (Fin n → P) * Radix.key _ (split P n u).2 := by
  change _ = _ + ((Radix.vector n (fun _ => P) (fun _ => b)).size) * _
  rfl

lemma unfoldArray {P : Type} [b : Radix P] {x : ∀ z, Fin (n z+1) → P}
    (h : Fast Γ (fun z => Radix.key _ (x z))) (w : Fast Γ (fun z => Radix.size (Fin (n z) → P))) :
    Fast Γ (fun z => Radix.key _ (split P (n z) (x z)).1) ∧
    Fast Γ (fun z => Radix.key _ (split P (n z) (x z)).2) := by
  have bnd (z : α) : Radix.key _ (split P (n z) (x z)).1 < Radix.size (Fin (n z) → P) :=
    (Radix.code (split P (n z) (x z)).1).isLt
  constructor
  · apply (h.mod w).congr
    intro z; rw [headTail,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bnd z)]
  · apply (h.div w).congr
    intro z
    rw [headTail, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (bnd z)),Nat.div_eq_of_lt (bnd z),zero_add]

lemma foldArray {P : Type} [b : Radix P] {x : ∀ z, Fin (n z) → P} {y : α → P}
    (h : Fast Γ (fun z => Radix.key _ (x z))) (k : Fast Γ (fun z => Radix.key _ (y z)))
    (w : Fast Γ (fun z => Radix.size (Fin (n z) → P))) :
    Fast Γ (fun z => Radix.key _ ((split P (n z)).symm (x z,y z))) := by
  apply (h.add (w.mul k)).congr
  intro z; rw [headTail,Equiv.apply_symm_apply]
#print axioms Fast.memo
#print axioms unfoldArray
end
end PriceTime
