import HalfGraph
import Remaining

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [DecidableEq R] {I L : Finset R} {n r t : ℕ} {J : Fin n ↪ R}

def diffAt [DecidableEq A] (x y : Fin n → A) := univ.filter (fun b => x b ≠ y b)

def kept {R A : Type} (I : Finset R) (S : R → Finset A) (x : R → A) :=
  ∀ i ∈ I, x i ∈ S i

theorem Remaining.positions (s : Remaining I L J r)
    (T : Finset ↥L) (D : Finset (Fin n)) (U : Finset R) (hu : U ⊆ I) :
    (T.map (Function.Embedding.subtype (· ∈ L)) ∪ D.map J ∪ U).card =
      T.card + D.card + U.card := by
  let F := Function.Embedding.subtype (· ∈ L)
  have H (i : R) (hi : i ∈ T.map F) : i ∈ L := by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    exact a.property
  have E : Disjoint (T.map F) (D.map J) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    exact (s.fresh b).2 (H _ hi)
  have B : Disjoint (T.map F ∪ D.map J) U := by
    apply disjoint_left.mpr
    intro i hi hj
    rcases mem_union.mp hi with a|a
    · exact disjoint_left.mp s.dis (H i a) (hu hj)
    · obtain ⟨b,_,rfl⟩ := mem_map.mp a
      exact (s.fresh b).1 (hu hj)
  rw [card_union_of_disjoint B,card_union_of_disjoint E,card_map,card_map]

variable [Fintype R] [DecidableEq A] (C : HalfCode R A r)
theorem HalfCode.distinguish (s : Remaining I L J r)
    (hr : n+t=r) {T : Finset ↥L} (ht : T.card = t)
    {D : Finset (Fin n)} {U : Finset R} (hu : U ⊆ I) (hc : U.card = D.card)
    (x : R → A) (y z : ↥C.words)
    (hy : readRows T (C.read L y) = readRows T (readRows L x))
    (hz : readRows T (C.read L z) = readRows T (readRows L x))
    (dy : diffAt (x ∘ J) (y.val ∘ J) = D) (dz : diffAt (x ∘ J) (z.val ∘ J) = D)
    (e : C.read U y = C.read U z) : y=z := by
  let P := T.map (Function.Embedding.subtype (· ∈ L)) ∪ Dᶜ.map J ∪ U
  have H : P.card = r := by
    rw [show P.card = _ from s.positions T Dᶜ U hu, card_compl,Fintype.card_fin,ht,hc]
    have := card_le_univ D
    rw [Fintype.card_fin] at this
    omega
  apply (C.half P H).1
  funext i
  have hi := i.property
  simp only [P,mem_union] at hi
  rcases hi with (a|a)|a
  · obtain ⟨k,hk,h⟩ := mem_map.mp a
    change y.val i.val = z.val i.val
    rw [← h]
    exact congrFun (hy.trans hz.symm) ⟨k,hk⟩
  · obtain ⟨k,hk,h⟩ := mem_map.mp a
    change y.val i.val = z.val i.val
    rw [← h]
    have B := mem_compl.mp hk
    have d1 : x (J k) = y.val (J k) := by
      by_contra v
      exact B (dy ▸ mem_filter.mpr ⟨mem_univ _,v⟩)
    have d2 : x (J k) = z.val (J k) := by
      by_contra v
      exact B (dz ▸ mem_filter.mpr ⟨mem_univ _,v⟩)
    exact d1.symm.trans d2
  · exact congrFun e ⟨i.val,a⟩

end Candidate
