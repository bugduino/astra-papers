import LeafGroup
import BoxSigned
import RealMatch
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
namespace Plan
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A] [Fintype A]
  [DecidableEq A] {S P I : R → Type} [∀ i, AddCommGroup (S i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Fintype (S i)]
  (F : ∀ i, Plan A (S i) (P i) (I i)) {r : ℕ}
open Box Net

def expand : (R → A) × (∀ i, S i) ↪ ((Σ i, I i) → A) where
  toFun p := allPorts F (encode (fun i => (F i).atHeight 0) p)
  inj' := by
    intro x y he
    apply (encode (fun i => (F i).atHeight 0)).injective
    funext j
    exact (F j).inj (funext fun k => congrFun he ⟨j,k⟩)

omit [DecidableEq R] [DecidableEq A] in
theorem expand_word (C : HalfCode R A r) (x : ↥C.words × (∀ i, S i)) :
    expand F (x.1.val,x.2) = signal F C x := rfl

theorem signed_image (C : HalfCode R A r) (σ : (R → A) → Bool) :
    On (signal F C) (fiberLift (expand F) (target C σ)) := by
  intro p
  by_cases h : ∃ t, expand F t = p
  · obtain ⟨⟨w,z⟩,rfl⟩ := h
    have H : (∃ x, signal F C x = expand F (w,z)) ↔ w ∈ C.words := by
      constructor
      · rintro ⟨x,hx⟩
        have eq : (x.1.val,x.2) = (w,z) := (expand F).injective hx
        have E : x.1.val = w := congrArg Prod.fst eq
        exact E ▸ x.1.property
      · intro hw
        exact ⟨(⟨w,hw⟩,z),rfl⟩
    rw [fiberLift,(expand F).injective.extend_apply]
    by_cases hw : w ∈ C.words
    · rw [if_pos (H.mpr hw)]
      cases Hσ : σ w <;> simp [Box.target,hw,marked,Hσ]
    · rw [if_neg (mt H.mp hw)]
      simp [Box.target,hw]
  · have K : ¬∃ x, signal F C x = p := fun ⟨x,hx⟩ => h ⟨(x.1.val,x.2),hx⟩
    rw [if_neg K,fiberLift,Function.extend_apply' _ _ _ h]
    simp
end Plan
end Candidate.Row
