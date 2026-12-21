import SampleBits
import Loop
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 360000
set_option maxRecDepth 4096
variable {α β : Type} {Γ : Ctx α} {Δ : Ctx β} {g : β → α}
  {A B : α → Type} [∀ x, Radix (A x)] [∀ x, Radix (B x)]

theorem Domain.natSum [∀ x, Fintype (A x)] (h : Domain Γ A) (f : ∀ x, A x → ℕ)
    (q : ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
      ∀ i : ∀ y, A (g y), Fast Δ (fun y => Radix.key _ (i y)) → Fast Δ (fun y => f (g y) (i y))) :
    Fast Γ (fun x => ∑ j, f x j) := by
  let n (x : α) := Radix.size (A x) - 1
  have eq (x : α) : n x + 1 = Radix.size (A x) := Nat.sub_add_cancel (h.pos x)
  let r (x : α) : Fin (n x+1) ≃ A x := (finCongr (eq x)).trans (@Radix.code (A x) _).symm
  have s : Small Γ n := h.bound.mono fun _ => Nat.sub_le ..
  have hi : Fast (push Γ n) (fun z => Radix.key _ (r z.1 z.2)) := by
    apply (Fast.counter s).congr
    intro z; simp [r,Radix.key]
  have w := q (Ext.step Γ n) (fun z => r z.1 z.2) hi
  apply (Fast.finSum (h.length.sub (.num 1)) s (fun x j => f x (r x j)) w).congr
  exact fun x => Equiv.sum_comp (r x) (f x)

lemma foldCode {B : Type} [b : Radix B] (n : ℕ) (f : Fin n → B) :
    ((Radix.vector n (fun _ => B) (fun _ => b)).code f).val =
    ∑ i, b.size ^ (n-(i.val+1)) * Radix.key _ (f i) := by
  induction n with
  | zero =>
    have t : ∀ x : Fin 1, x.val = 0 := by intro x; omega
    rw [sum_of_isEmpty]
    exact t _
  | succ n ih =>
    let a := Radix.vector n (fun _ => B) (fun _ => b)
    have h : a.size = b.size ^ n := by
      have u := vecSize (fun _ => b.size) n (fun _ => B) (fun _ => b) (fun _ => rfl)
      simpa only [factors,prod_const,card_range] using u
    change (a.code (fun j => f j.succ)).val + a.size * Radix.key _ (f 0) = _
    conv => lhs; rhs; lhs; rw [h]
    rw [Fin.sum_univ_succ,add_comm]
    simp only [Fin.val_zero,zero_add,Nat.add_sub_cancel,Fin.val_succ,Nat.add_sub_add_right]
    exact congrArg (_ + ·) (ih (fun j => f j.succ))

lemma sumCode {A B : Type} [Fintype A] [a : Radix A] [b : Radix B] (f : A → B) :
    Radix.key _ f = ∑ i, b.size ^ (a.size-(Radix.key _ i + 1)) * Radix.key _ (f i) := by
  have u := foldCode (B:=B) a.size (fun j => f (a.code.symm j))
  rw [←Equiv.sum_comp a.code] at u
  simp only [Equiv.symm_apply_apply] at u
  exact u

theorem Domain.tabulate [∀ x, Fintype (A x)] (h : Domain Γ A) (f : ∀ x, A x → B x)
    (c : Fast Γ (fun x => Radix.size (B x)))
    (q : ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
      ∀ i : ∀ y, A (g y), Fast Δ (fun y => Radix.key _ (i y)) →
      Fast Δ (fun y => Radix.key _ (f (g y) (i y)))) :
    Fast Γ (fun x => Radix.key _ (f x)) := by
  simp only [sumCode (f _)]
  apply h.natSum
  intro β Δ g e i k
  exact ((e.fast c).power ((e.fast h.length).sub (k.add (.num 1)))
    ((e.small h.bound).mono fun _ => Nat.sub_le ..)).mul (q e i k)

theorem Ext.state (Γ : Ctx α) (n : α → ℕ) (f : α → ℕ → ℕ) :
    Ext Γ (PriceTime.state Γ n f) Sigma.fst := by
  refine ⟨?_,fun u => u.lift n⟩
  intro a u
  obtain ⟨c,h,t,s⟩ := u
  exact ⟨c.tail.tail,fun z => h z.1,(Small.num 1).add ((Small.num 1).add (t.lift n)),s.lift n⟩

lemma fixedMap {X Y : Type} [Radix X] [Radix Y] (f : X → Y) {a : α → X}
    (h : Fast Γ (fun x => Radix.key _ (a x))) :
    Fast Γ (fun x => Radix.key _ (f (a x))) :=
  Fast.entry (v:=fun _ => f) (i:=a) (.num _) h (.num _) (.num _) (.num _)

lemma combine {a : ∀ x, A x} {b : ∀ x, B x}
    (h : Fast Γ (fun x => Radix.key _ (a x))) (k : Fast Γ (fun x => Radix.key _ (b x)))
    (s : Fast Γ (fun x => Radix.size (B x))) :
    Fast Γ (fun x => Radix.key _ (a x,b x)) := k.add (s.mul h)

#print axioms Domain.tabulate
#print axioms fixedMap
end
end PriceTime
