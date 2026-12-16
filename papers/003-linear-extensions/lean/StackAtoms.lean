import StackSyntax

/-! The finite list of primitive operations, compiled against the
layout at their source and destination types. -/
namespace Study003.Stacks.Compiled
open Register Sweep
variable {A B C D : Type} [Size A] [Size B] [Size C] [Size D]

theorem simple (o : Op A B) (f : Column (Ports A) → Ports B → Edit (Ports A))
    (h : ∀ x, act (encode x) (f (tops (encode x))) = encode (o.run x).1)
    (pos : ∀ x, 0 < (o.run x).2) : Compiled o := by
  refine ⟨Box.atom f,fun x => ⟨1,by have := pos x; omega,?_⟩⟩
  rw [← h]
  exact Box.basic f _

theorem pass : Compiled (.pass : Op A A) :=
  simple _ (fun _ => Edit.copy) (fun _ => rfl) (fun _ => Nat.one_pos)

theorem init : Compiled (.init : Op A (A × Unit)) := by
  refine simple _ (fun _ => cat Edit.copy Empty.elim) ?_ (fun _ => Nat.one_pos)
  intro x
  funext i
  rcases i with (_ | i)
  · rfl
  · exact Empty.elim i

theorem done : Compiled (.done : Op (A × Unit) A) :=
  simple _ (fun _ => Edit.copy ∘ Sum.inl) (fun _ => rfl) (fun _ => Nat.one_pos)

theorem swap : Compiled (.swap : Op (A × B) (B × A)) := by
  refine simple _ (fun _ => cat (Edit.copy ∘ Sum.inr) (Edit.copy ∘ Sum.inl)) ?_
    (fun _ => Nat.one_pos)
  intro x
  funext i
  cases i <;> rfl

theorem zip : Compiled (.zip : Op ((A × B) × (C × D)) ((A × C) × (B × D))) := by
  refine simple _ (fun _ => cat
    (cat (fun i => .copy (.inl (.inl i))) (fun j => .copy (.inr (.inl j))))
    (cat (fun i => .copy (.inl (.inr i))) (fun j => .copy (.inr (.inr j)))))
    ?_ (fun _ => Nat.one_pos)
  intro x
  funext i
  rcases i with ((_ | _) | (_ | _)) <;> rfl

theorem flag (b : Bool) : Compiled (.flag b) :=
  simple _ (fun _ _ => .bit b) (fun _ => rfl) (fun _ => Nat.one_pos)

theorem dup : Compiled .dup := by
  refine simple _ (fun _ _ => .copy ()) ?_ (fun _ => Nat.one_pos)
  intro x
  funext i
  cases i <;> rfl

theorem forget : Compiled .forget :=
  simple _ (fun _ => Empty.elim) (fun _ => funext (fun i => Empty.elim i)) (fun _ => Nat.one_pos)

theorem void : Compiled .void :=
  simple _ (fun _ => Empty.elim) (fun _ => funext (fun i => Empty.elim i)) (fun _ => Nat.one_pos)

theorem zero : Compiled .zero :=
  simple _ (fun _ _ => .clear) (fun _ => rfl) (fun _ => Nat.one_pos)

theorem inc : Compiled .inc :=
  simple _ (fun _ _ => .push true ()) (fun _ => rfl) (fun _ => Nat.one_pos)

theorem dec : Compiled .dec := by
  refine simple _ (fun _ _ => .pop ()) ?_ (fun _ => Nat.one_pos)
  intro n
  cases n <;> rfl

theorem empty : Compiled .empty := by
  refine simple _ (fun v _ => .bit (v ()).isNone) ?_ (fun _ => Nat.succ_pos _)
  intro n
  cases n <;> rfl

theorem nil : Compiled .nil :=
  simple _ (fun _ _ => .clear) (fun _ => rfl) (fun _ => Nat.one_pos)

theorem push (b : Bool) : Compiled (.push b) :=
  simple _ (fun _ _ => .push b ()) (fun _ => rfl) (fun _ => Nat.one_pos)

theorem pop : Compiled .pop :=
  simple _ (fun _ _ => .pop ()) (fun _ => rfl) (fun _ => Nat.one_pos)

theorem head : Compiled .head := by
  refine simple _ (fun v _ => .bit ((v ()).getD false)) ?_ (fun _ => Nat.succ_pos _)
  intro x
  cases x <;> rfl

end Study003.Stacks.Compiled
