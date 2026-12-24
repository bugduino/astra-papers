import CharReverse
import LeafGroup
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical

namespace Dual
variable {I A : Type} [Fintype I] [DecidableEq I] [AddCommGroup A] [Fintype A]
  (H : AddSubgroup (I → A)) (D : Finset I) (o : I ↪ ℕ)

def Backward {X : Type} (w : X → I → A) (D : Finset I) (o : I ↪ ℕ) :=
  Function.Bijective (fun x => readRows Dᶜ (w x)) ∧
  ∀ i ∈ D, ∀ x y, (∀ j ∈ Dᶜ, o i < o j → w x j = w y j) → w x i = w y i

theorem on_range {X : Type} (w : X → I → A) (hr : ∀ p, p ∈ H ↔ ∃ x, w x = p)
    (hu : Sweep.Rule w o D) (hb : Function.Bijective (fun x => readRows D (w x))) :
    Backward (port H) D o := by
  have E (x : H) : ∃ t, w t = x.val := (hr x.val).mp x.property
  have P : Function.Bijective (fun x : H => readRows D x.val) := by
    constructor
    · intro x y he
      obtain ⟨u,eu⟩ := E x
      obtain ⟨v,ev⟩ := E y
      apply Subtype.ext
      rw [← eu,← ev]
      exact congrArg w (hb.1 (show readRows D (w u) = readRows D (w v) by rw [eu,ev]; exact he))
    · intro a
      obtain ⟨t,ht⟩ := hb.2 a
      exact ⟨⟨w t,(hr _).mpr ⟨t,rfl⟩⟩,ht⟩
  apply check_side H D P o
  intro x y i h
  obtain ⟨u,eu⟩ := E x
  obtain ⟨v,ev⟩ := E y
  rw [← eu,← ev] at h ⊢
  exact Sweep.causal w o D hu u v i h

omit [Fintype A] in
theorem Backward.translate {X : Type} (w : X → I → A) (h : Backward w D o) (b : I → A) :
    Backward (fun x => w x - b) D o := by
  constructor
  · exact (Equiv.subRight (readRows Dᶜ b)).bijective.comp h.1
  · intro i hi x y he
    simp only [Pi.sub_apply,sub_left_inj] at he ⊢
    exact h.2 i hi x y he

end Dual
namespace Plan
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A] [Fintype A]
  [DecidableEq A] {S P I : R → Type} [∀ i, AddCommGroup (S i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Fintype (S i)]
  (F : ∀ i, Plan A (S i) (P i) (I i)) {r : ℕ}
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Fix the dual alphabet labels and the check code using the additive
reference alone. Each order has a single choice of complementary inputs.
The tile itself can then use any half code. -/
theorem opposite (ha : ∀ i, (F i).additive) (M : LinearHalf R A r)
    (hq : 1 < Fintype.card A) (o : (Σ i, I i) ↪ ℕ) :
    ∃ D : Finset (Σ i, I i),
      (∀ b, Dual.Backward (fun x => Dual.port (support F ha M) x - b) D o) ∧
      ∀ (C : HalfCode R A r) (b : (Σ i, I i) → A),
        Sweep.Rule (fun x => signal F C x - b) o D ∧
        Function.Bijective (fun x => readRows D (signal F C x - b)) := by
  obtain ⟨D,h⟩ := chamber F r hq o
  refine ⟨D,?_,h⟩
  have E := h M.toHalfCode 0
  simp only [sub_zero] at E
  exact Dual.Backward.translate _ _ _ (Dual.on_range _ D o _ (corresponds F ha M) E.1 E.2)

end Plan
end Candidate.Row
