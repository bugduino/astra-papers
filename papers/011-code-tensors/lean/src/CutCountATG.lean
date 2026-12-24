import CutBlocks
noncomputable section
namespace Candidate.ATG
open Finset
open scoped Classical
variable {X Y Z : Type} [Fintype Z] [AddCommGroup Z] [AddCommGroup X] [AddCommGroup Y]
  (l : Z →+ X) (r : Z →+ Y)

def Joint {X Y Z : Type} [AddCommGroup Z] [AddCommGroup X] [AddCommGroup Y]
    (l : Z →+ X) (r : Z →+ Y) := ∀ a b, l a = l b → r a = r b → a = b

theorem right_size :
    (univ.image r).card = (states l r).card * (columns l r 0).card := by
  have K : univ.image r = (states l r).biUnion id := by
    ext y
    rw [mem_image,mem_biUnion]
    constructor
    · rintro ⟨z,_,rfl⟩
      exact ⟨columns l r z,mem_image.mpr ⟨z,mem_univ _,rfl⟩,own l r z⟩
    · rintro ⟨B,hB,hy⟩
      obtain ⟨z,_,rfl⟩ := mem_image.mp hB
      obtain ⟨t,_,e⟩ := (in_columns l r z y).mp hy
      exact ⟨t,mem_univ _,e⟩
  have hd : (states l r).toSet.PairwiseDisjoint id := by
    intro B hB C hC ne
    exact disjoint_left.mpr fun {y} hy hx =>
      ne (congrArg Subtype.val (separated l r ⟨B,hB⟩ ⟨C,hC⟩ y hy hx))
  rw [K,card_biUnion hd]
  trans (∑ _B ∈ states l r, (columns l r 0).card)
  · apply sum_congr rfl
    intro B hB
    obtain ⟨z,_,rfl⟩ := mem_image.mp hB
    exact columns_card l r z
  simp

theorem left_size (h : Joint l r) :
    Fintype.card Z = (univ.image l).card * (columns l r 0).card := by
  rw [← card_univ,card_eq_sum_card_image l]
  trans (∑ _a ∈ univ.image l, (columns l r 0).card)
  · apply sum_congr rfl
    intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    rw [← columns_card l r z,columns]
    symm
    apply card_image_iff.mpr
    intro u hu v hv e
    exact h u v ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) e
  simp

theorem state_size (h : Joint l r) :
    (states l r).card * Fintype.card Z = (univ.image l).card * (univ.image r).card := by
  rw [left_size l r h,right_size l r,mul_left_comm]
end Candidate.ATG
