import Circuit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
A compiler for monotone DNFs into the topologically numbered circuit
model. It uses min/max only, and the only constants are 0 and 1.
-/
namespace Comparison.Direct
open Finset
open scoped Classical
noncomputable section

variable {E : Type} {s : ℕ}

def BitWire : Wire E s → Prop
  | .const r => r = 0 ∨ r = 1
  | _ => True

def Boolean (C : Circuit E s) :=
  BitWire C.out ∧ ∀ i, BitWire (C.left i) ∧ BitWire (C.right i) ∧
    (C.op i = min ∨ C.op i = max)

private def raise : Wire E s → Wire E (s+1)
  | .input e => .input e
  | .const r => .const r
  | .gate i => .gate i.castSucc

private theorem raise_bit {w : Wire E s} (h : BitWire w) : BitWire (raise w) := by
  cases w <;> exact h

private theorem raise_last (w : Wire E s) : (raise w).earlier (Fin.last s) := by
  cases w with
  | input | const => trivial
  | gate i => exact Fin.castSucc_lt_last i

private theorem raise_earlier {w : Wire E s} {i : Fin s}
    (h : w.earlier i) : (raise w).earlier i.castSucc := by
  cases w with
  | input | const => trivial
  | gate j => exact Fin.castSucc_lt_castSucc_iff.mpr h

variable (C : Circuit E s) (a b : Wire E s)
    (f : ℝ → ℝ → ℝ) (hf : Increasing f)

private def push : Circuit E (s+1) where
  left := Fin.lastCases (raise a) (fun i => raise (C.left i))
  right := Fin.lastCases (raise b) (fun i => raise (C.right i))
  op := Fin.lastCases f C.op
  out := .gate (Fin.last s)
  ltL := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact raise_last _
    | cast j => rw [Fin.lastCases_castSucc]; exact raise_earlier (C.ltL j)
  ltR := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact raise_last _
    | cast j => rw [Fin.lastCases_castSucc]; exact raise_earlier (C.ltR j)
  mono := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact hf
    | cast j => rw [Fin.lastCases_castSucc]; exact C.mono _

private theorem push_boolean (hC : Boolean C) (ha : BitWire a) (hb : BitWire b)
    (hop : f = min ∨ f = max) : Boolean (push C a b f hf) := by
  refine ⟨trivial,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [push,Fin.lastCases_last]
    exact ⟨raise_bit ha,raise_bit hb,hop⟩
  | cast j =>
    simp only [push,Fin.lastCases_castSucc]
    exact ⟨raise_bit (hC.2 j).1,raise_bit (hC.2 j).2.1,(hC.2 j).2.2⟩

private theorem push_old (x : E → Bool) (w : Wire E s) :
    (push C a b f hf).val x (raise w) = C.val x w := by
  cases w with
  | input | const => simp [raise]
  | gate i =>
    rw [raise,Circuit.val_gate,Circuit.val_gate C]
    rw [show (push C a b f hf).op i.castSucc = C.op i by simp [push],
        show (push C a b f hf).left i.castSucc = raise (C.left i) by simp [push],
        show (push C a b f hf).right i.castSucc = raise (C.right i) by simp [push],
        push_old x (C.left i),push_old x (C.right i)]
termination_by w.depthIndex
decreasing_by
  · exact Wire.depth_lt (C.ltL i)
  · exact Wire.depth_lt (C.ltR i)

private theorem push_eval (x : E → Bool) :
    (push C a b f hf).eval x = f (C.val x a) (C.val x b) := by
  change (push C a b f hf).val x (.gate (Fin.last s)) = _
  rw [Circuit.val_gate]
  rw [show (push C a b f hf).op (Fin.last s) = f by simp [push],
      show (push C a b f hf).left (Fin.last s) = raise a by simp [push],
      show (push C a b f hf).right (Fin.last s) = raise b by simp [push],
      push_old,push_old]

private theorem val_out (v w : Wire E s) (x : E → Bool) :
    ({ C with out := v } : Circuit E s).val x w = C.val x w := by
  cases w with
  | input | const => simp
  | gate i =>
    rw [Circuit.val_gate,Circuit.val_gate C]
    exact congrArg₂ (C.op i) (val_out v (C.left i) x) (val_out v (C.right i) x)
termination_by w.depthIndex
decreasing_by
  · exact Wire.depth_lt (C.ltL i)
  · exact Wire.depth_lt (C.ltR i)

private theorem min_mono : Increasing min := fun _ _ _ _ h h' => min_le_min h h'

private theorem max_mono : Increasing max := fun _ _ _ _ h h' => max_le_max h h'

private theorem bit_min (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)] :
    min (if p then (1:ℝ) else 0) (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases h : p <;> by_cases h' : q <;> simp [h,h',min_def]

private theorem bit_max (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∨ q)] :
    max (if p then (1:ℝ) else 0) (if q then 1 else 0) = if p ∨ q then 1 else 0 := by
  by_cases h : p <;> by_cases h' : q <;> simp [h,h',max_def]

private theorem extend_and (hC : Boolean C) (A : Finset E) :
    ∃ (t : ℕ) (D : Circuit E t) (v : Wire E t), t = s + A.card ∧
      Boolean D ∧ BitWire v ∧
      ∀ x : E → Bool, D.val x v = C.eval x ∧
        D.eval x = if ∀ a ∈ A, x a = true then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨s,{ C with out := .const 1 },C.out,rfl,⟨.inr rfl,hC.2⟩,hC.1,?_⟩
    intro x
    exact ⟨val_out C _ _ _,by simp [Circuit.eval]⟩
  | @insert a A ha ih =>
    obtain ⟨t,D,v,ht,hd,hv,he⟩ := ih
    refine ⟨t+1,push D (.input a) D.out min min_mono, raise v,
      by rw [card_insert_of_not_mem ha,ht,Nat.add_assoc],
      push_boolean _ _ _ _ _ hd trivial hd.1 (.inl rfl),raise_bit hv,?_⟩
    intro x
    constructor
    · rw [push_old,(he x).1]
    · rw [push_eval,Circuit.val_input]
      change min _ (D.eval x) = _
      simp only [(he x).2,forall_mem_insert]
      exact bit_min _ _

private def zero (E : Type) : Circuit E 0 where
  left := Fin.elim0
  right := Fin.elim0
  op := Fin.elim0
  out := .const 0
  ltL := fun i => Fin.elim0 i
  ltR := fun i => Fin.elim0 i
  mono := fun i => Fin.elim0 i

/-- Each clause uses one AND for each edge (starting from 1), and is then
OR'ed into the result (starting from 0). -/
theorem compile_dnf {I : Type} (A : Finset I) (edges : I → Finset E) :
    ∃ (t : ℕ) (D : Circuit E t), t = (∑ i ∈ A, ((edges i).card + 1)) ∧ Boolean D ∧
      ∀ x : E → Bool, D.eval x = if ∃ i ∈ A, ∀ e ∈ edges i, x e = true then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨0, zero E, by simp, ⟨Or.inl rfl,fun i => Fin.elim0 i⟩,?_⟩
    intro x
    simp [Circuit.eval,zero]
  | @insert i A hi ih =>
    obtain ⟨s,C,hs,hc,he⟩ := ih
    obtain ⟨t,D,v,ht,hd,hv,hval⟩ := extend_and C hc (edges i)
    refine ⟨t+1,push D D.out v max max_mono,by rw [sum_insert hi,ht,hs]; omega,
      push_boolean _ _ _ _ _ hd hd.1 hv (.inr rfl),?_⟩
    intro x
    rw [push_eval,(hval x).1, he]
    change max (D.eval x) _ = _
    simp only [(hval x).2,exists_mem_insert]
    exact bit_max _ _

end
end Comparison.Direct
