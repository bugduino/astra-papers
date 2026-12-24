import Moving535
import PinCode
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {I : Finset R}
  {r t : ℕ}

namespace HalfCode
variable (M : HalfCode R A r)
def pinnedWords (P : Finset ↥I) (a : I → A) (D : Finset ↥Iᶜ) (b : D → A) :=
  univ.filter (fun y : ↥Dᶜ → A =>
    ∃ w : ↥M.words, M.read Iᶜ w = mergeRows D b y ∧ ∀ i ∈ P, M.read I w i = a i)

omit [Fintype A] [DecidableEq A] in
theorem pinned_unique (P : Finset ↥I) (a : I → A) (V : Finset ↥Iᶜ)
    (size : P.card + V.card = r) (y z : ↥M.words)
    (hy : ∀ i ∈ P, M.read I y i = a i) (hz : ∀ i ∈ P, M.read I z i = a i)
    (E : ∀ i ∈ V, M.read Iᶜ y i = M.read Iᶜ z i) : y=z := by
  let l := Function.Embedding.subtype (· ∈ I)
  let m := Function.Embedding.subtype (· ∈ Iᶜ)
  have dis : Disjoint (P.map l) (V.map m) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨k,_,rfl⟩ := mem_map.mp hi
    obtain ⟨u,_,e⟩ := mem_map.mp hj
    exact mem_compl.mp u.property ((show u.val = k.val from e).symm ▸ k.property)
  apply (M.half (P.map l ∪ V.map m)
    (by rw [card_union_of_disjoint dis,card_map,card_map,size])).1
  funext i
  change y.val i.val = z.val i.val
  rcases mem_union.mp i.property with h|h
  · obtain ⟨k,hk,e⟩ := mem_map.mp h
    rw [← e]
    exact (hy k hk).trans (hz k hk).symm
  · obtain ⟨k,hk,e⟩ := mem_map.mp h
    rw [← e]
    exact E k hk

theorem pin_separates (P : Finset ↥I) (a : I → A) (D : Finset ↥Iᶜ) (b : D → A)
    (size : P.card + D.card + t = r) :
    Separates t (fun y : ↥(M.pinnedWords P a D b) => y.val) := by
  intro T ht y z he
  let f := Function.Embedding.subtype (· ∈ Dᶜ)
  have dis : Disjoint D (T.map f) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨k,_,rfl⟩ := mem_map.mp h
    exact mem_compl.mp k.property hj
  obtain ⟨v,hv,mv⟩ := (mem_filter.mp y.property).2
  obtain ⟨w,hw,mw⟩ := (mem_filter.mp z.property).2
  have E : v=w := by
    refine M.pinned_unique P a (D ∪ T.map f) ?_ v w mv mw ?_
    · rw [card_union_of_disjoint dis,card_map,ht,← add_assoc,size]
    intro i hi
    rw [hv,hw]
    rcases mem_union.mp hi with h|h
    · simp [mergeRows,h]
    · obtain ⟨k,hk,rfl⟩ := mem_map.mp h
      simpa [f,mergeRows,mem_compl.mp k.property] using he k hk
  rw [E,hw] at hv
  exact Subtype.ext (congrArg Prod.snd ((pairLabels D).symm.injective
    (show (pairLabels D).symm (b,y.val) = (pairLabels D).symm (b,z.val) from hv.symm)))

end HalfCode
end Candidate
