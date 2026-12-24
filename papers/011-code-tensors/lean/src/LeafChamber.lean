import LeafSweep
import LeafExpose
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical

namespace Sweep
variable {X I A : Type} [AddCommGroup A] (w : X → I → A)
  (o : I ↪ ℕ) (D : Finset I)

theorem translate (h : Rule w o D) (b : I → A) : Rule (fun x => w x - b) o D := by
  intro i x
  constructor
  · intro hi a
    obtain ⟨y,hy,e⟩ := (h i x).1 hi (a + b i)
    exact ⟨y,fun j hj => by simp [hy j hj],by simp [e]⟩
  · intro hi y hy
    simp only [Pi.sub_apply,sub_left_inj] at hy ⊢
    exact (h i x).2 hi y hy
end Sweep

namespace Plan
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A] [Fintype A]
  [DecidableEq A] {S P I : R → Type} [∀ i, AddCommGroup (S i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Fintype (S i)]
  (F : ∀ i, Plan A (S i) (P i) (I i)) {r : ℕ}

variable [∀ i, Fintype (I i)]

/-- Fix one order, including any tie breaks. The free slots are chosen
before both the word set and all local translations. Every assignment on
these slots extends uniquely, and decoding only uses inputs seen so far. -/
theorem chamber (r : ℕ) (hq : 1 < Fintype.card A) (o : (Σ i, I i) ↪ ℕ) :
    ∃ D : Finset (Σ i, I i), ∀ (C : HalfCode R A r) (b : (Σ i, I i) → A),
      Sweep.Rule (fun x => signal F C x - b) o D ∧
      Function.Bijective (fun x => readRows D (signal F C x - b)) := by
  choose e he using fun V => any_set F V r
  refine ⟨Sweep.chosen o e,?_⟩
  intro C b
  have hw := Sweep.from_counts (signal F C) o e hq (fun V => he V C)
  have ht := Sweep.translate _ _ _ hw b
  have hc : Nonempty ↥C.words := Fintype.card_pos_iff.mp
    (by rw [C.word_count]; exact pow_pos (by omega) _)
  exact ⟨ht,Sweep.project _ _ _ ht (fun x y h => signal_inj F C (sub_left_inj.mp h))⟩

end Plan
end Candidate.Row
