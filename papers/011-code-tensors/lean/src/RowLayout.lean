import ProductBound
import Relabel
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] {I : Finset R} {n r t : ℕ}

structure Layout (I : Finset R) (n r : ℕ) where
  D : Finset ↥Iᶜ
  L : Finset R
  aux : Fin n ≃ ↥D
  mov : ↥L ≃ ↥Dᶜ
  place : ∀ i, (mov i).val.val = i.val
  J : Fin n ↪ R
  placeJ : ∀ i, J i = (aux i).val.val
  valid : Remaining I L J r

theorem layout_exists (sz : Fintype.card R = 2*r) (hr : n+t=r) (hn : I.card=n)
    (ht : 1 ≤ t) : Nonempty (Layout I n r) := by
  obtain ⟨D,_,hd⟩ := exists_subset_card_eq
    (s := (univ : Finset ↥Iᶜ)) (n := n) (by rw [card_univ,Fintype.card_coe,card_compl,sz]; omega)
  let e := (Fintype.equivFinOfCardEq (α := ↥D) (by rw [Fintype.card_coe,hd])).symm
  let l := Function.Embedding.subtype (· ∈ Iᶜ)
  let L := Dᶜ.map l
  have E : L.card = 2*t := by
    rw [show L.card = _ from card_map l,card_compl,Fintype.card_coe,card_compl,sz,hd]
    omega
  let f : ↥Dᶜ → ↥L := fun i => ⟨i.val.val, mem_map.mpr ⟨_,i.property,rfl⟩⟩
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥L => z.val) h)),?_⟩
    rw [Fintype.card_coe,Fintype.card_coe]
    exact (card_map l).symm
  let g := Equiv.ofBijective f bij
  let J := (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ D))).trans l
  refine ⟨⟨D,L,e,g.symm,?_,J,fun _ => rfl,?_⟩⟩
  · intro i
    exact congrArg Subtype.val (g.apply_symm_apply i)
  · refine ⟨?_,?_,by omega,by omega,by omega⟩
    · apply disjoint_left.mpr
      intro i hi
      obtain ⟨k,_,rfl⟩ := mem_map.mp hi
      exact mem_compl.mp k.property
    · intro i
      refine ⟨mem_compl.mp (e i).val.property,?_⟩
      intro h
      obtain ⟨k,hk,h⟩ := mem_map.mp h
      have eq : k = (e i).val := l.injective h
      exact mem_compl.mp hk (eq.symm ▸ (e i).property)

namespace Layout
variable (F : Layout I n r)
def pairs : (↥Iᶜ → A) ≃ ((↥F.L → A) × (Fin n → A)) :=
  ((pairLabels F.D).trans (Equiv.prodComm _ _)).trans
    ((F.mov.symm.arrowCongr (Equiv.refl A)).prodCongr
      (F.aux.symm.arrowCongr (Equiv.refl A)))

theorem pair_read (x : R → A) :
    F.pairs (readRows Iᶜ x) = (readRows F.L x,x ∘ F.J) := by
  apply Prod.ext
  · funext i
    exact congrArg x (F.place i)
  · funext i
    exact congrArg x (F.placeJ i).symm
end Layout
end Candidate
