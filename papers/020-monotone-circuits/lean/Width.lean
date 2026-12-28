import Dag
import Mathlib.Data.Fintype.Pi

/-! The search game of Section 7. A partial input is represented by its
domain and a total word, of which only the entries on the domain count. -/
namespace Comparison
open Finset
variable {I B A : Type} [DecidableEq I]

def Agrees (p : Finset I) (z z' : I → B) : Prop := ∀ i ∈ p, z i = z' i

/-- Finite winning strategies, with an explicit capacity (including a
fresh answer before any subsequent erasure). The `ask` branch has access
to its history, but must cover *every* new symbol, even on a repeat. -/
inductive Win (R : (I → B) → A → Prop) (s : ℕ) : Finset I → (I → B) → Prop
 | done {p z} (small : p.card ≤ s) (a : A)
     (valid : ∀ z', Agrees p z z' → R z' a) : Win R s p z
 | erase {p z q} (small : p.card ≤ s) (sub : q ⊆ p)
     (next : Win R s q z) : Win R s p z
 | ask {p z} (i : I) (fresh : i ∉ p)
     (next : ∀ b, Win R s (insert i p) (Function.update z i b)) :
     Win R s p z

namespace Win
variable {R : (I → B) → A → Prop} {s : ℕ} {p : Finset I} {z : I → B}

theorem size [Nonempty B] (h : Win R s p z) : p.card ≤ s := by
  induction h with
  | done h _ _ | erase h _ _ _ => exact h
  | ask i hi _ ih =>
    have H := ih (Classical.arbitrary B)
    rw [card_insert_of_not_mem hi] at H
    exact Nat.le_of_succ_le H

theorem congr (h : Win R s p z) {w} (he : Agrees p z w) : Win R s p w := by
  induction h generalizing w with
  | done hs a hv =>
    exact .done hs a fun u hu => hv u fun i hi => (he i hi).trans (hu i hi)
  | erase hs hq _ ih =>
    exact .erase hs hq (ih fun i hi => he i (hq hi))
  | ask i hi _ ih =>
    refine .ask i hi fun b => ih b ?_
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simp
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [hji,he j hj]

theorem weaken (h : Win R s p z) {s'} (hh : s ≤ s') : Win R s' p z := by
  induction h with
  | done hs a hv => exact .done (hs.trans hh) a hv
  | erase hs hq _ ih => exact .erase (hs.trans hh) hq ih
  | ask i hi _ ih => exact .ask i hi ih

/-- Batch queries are legal one symbol at a time. -/
theorem batch {p : Finset I} {z : I → B} {q : Finset I} (hp : p ⊆ q) (hq : q.card ≤ s)
    (h : ∀ w, Agrees p z w → Win R s q w) : Win R s p z := by
  by_cases e : q ⊆ p
  · have := h z (fun _ _ => rfl)
    rwa [Subset.antisymm hp e]
  obtain ⟨i,hi,hip⟩ := not_subset.mp e
  refine .ask i hip fun b => batch (insert_subset hi hp) hq ?_
  intro w hw
  apply h
  intro j hj
  have hji : j ≠ i := fun he => hip (he ▸ hj)
  simpa [hji] using hw j (mem_insert_of_mem hj)
termination_by q.card - p.card
decreasing_by
  rw [card_insert_of_not_mem hip]
  have := card_lt_card (show p ⊂ q from ⟨hp,e⟩)
  omega

end Win

variable [Fintype I] [Nonempty B] {R : (I → B) → A → Prop}

def Can (R : (I → B) → A → Prop) (s : ℕ) := ∃ z, Win R s ∅ z

theorem read_all (hR : ∀ z, ∃ a, R z a) : Can R (Fintype.card I) := by
  refine ⟨fun _ => Classical.arbitrary B, Win.batch (q := univ) (empty_subset _) le_rfl ?_⟩
  intro w _
  obtain ⟨a,ha⟩ := hR w
  refine .done le_rfl a fun w' hw' => ?_
  rwa [show w' = w from funext fun i => (hw' i (mem_univ i)).symm]

noncomputable def width (hR : ∀ z, ∃ a, R z a) : ℕ := by
  classical
  exact Nat.find (show ∃ s, Can R s from ⟨_,read_all hR⟩)

theorem width_spec (hR : ∀ z, ∃ a, R z a) : Can R (width hR) := by
  classical
  exact Nat.find_spec (show ∃ s, Can R s from ⟨_,read_all hR⟩)

theorem width_le (hR : ∀ z, ∃ a, R z a) {s} (h : Can R s) : width hR ≤ s := by
  classical
  exact Nat.find_min' (show ∃ s, Can R s from ⟨_,read_all hR⟩) h

theorem width_le_card (hR : ∀ z, ∃ a, R z a) : width hR ≤ Fintype.card I :=
  width_le hR (read_all hR)

def liftIndex {M : Type} (R : (I → B) → A → Prop) (x : I → M) (y : I × M → B) :
    A → Prop := R fun i => y (i,x i)

end Comparison
