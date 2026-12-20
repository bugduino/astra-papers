import Local16
import Heavy
namespace Astra.Finite.Fixed
noncomputable section
open Classical Finset
variable {I P Q X : Type} [Fintype I] [Fintype Q] [Fintype X] [Fintype P]
variable (G : Groups P Q) (e : X ≃ I × P)

def occ {A B : Type} [Fintype B] (U : Groups A B) (x : A) :=
  (univ.filter fun q => x ∈ U q).card

def cell (i : I) (q : Q) : Finset X := (G q).image fun p => e.symm (i,p)

lemma cell_in (i : I) (p : P) (j : I) (q : Q) :
    e.symm (i,p) ∈ cell G e j q ↔ i = j ∧ p ∈ G q := by
  simp [cell,eq_comm,and_comm]

lemma cell_card (i : I) (q : Q) : (cell G e i q).card ≤ (G q).card := card_image_le

lemma cell_load (hl : ∀ p, occ G p ≤ 16) (x : X) :
    occ (fun j : I × Q => cell G e j.1 j.2) x ≤ 16 := by
  obtain ⟨⟨i,p⟩,rfl⟩ := e.symm.surjective x
  unfold occ at *
  rw [card_filter,Fintype.sum_prod_type]
  simp only [cell_in,ite_and]
  rw [sum_eq_single i]
  · have hh := hl p; rw [card_filter] at hh; simpa only [if_true] using hh
  · intro j _ hj; simp [Ne.symm hj]
  · simp

lemma cell_single (S : Finset X) (i : I) (p : P) (q : Q)
    (h : G q ∩ (univ.filter fun a => e.symm (i,a) ∈ S) = {p}) :
    cell G e i q ∩ S = {e.symm (i,p)} := by
  ext x
  obtain ⟨⟨j,u⟩,rfl⟩ := e.symm.surjective x
  by_cases he : j = i
  · subst j
    have hh := Finset.ext_iff.mp h u
    simpa [cell_in] using hh
  · simp [cell_in,he]

lemma score_layer (S : Finset X) :
    ∑ i, ∑ p ∈ (univ.filter fun a => e.symm (i,a) ∈ S),
        solos G (univ.filter fun a => e.symm (i,a) ∈ S) p ≤
      ∑ x ∈ S, solos (fun j : I × Q => cell G e j.1 j.2) S x := by
  let f (x : X) := solos (fun j : I × Q => cell G e j.1 j.2) S x
  let k := fun x => if x ∈ S then f x else 0
  have ht := Equiv.sum_comp e.symm k
  rw [Fintype.sum_prod_type] at ht
  change _ ≤ ∑ x ∈ S, f x
  have hh : ∑ i, ∑ p ∈ (univ.filter fun a => e.symm (i,a) ∈ S), f (e.symm (i,p)) =
      ∑ x ∈ S, f x := by simpa [k,← sum_filter] using ht
  rw [← hh]
  refine sum_le_sum fun i _ => sum_le_sum fun p _ => ?_
  unfold f solos
  let A := univ.filter fun q => G q ∩ (univ.filter fun a => e.symm (i,a) ∈ S) = {p}
  have eq : (A.image (Prod.mk i)).card = A.card := card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
  change A.card ≤ _
  rw [← eq]
  apply card_le_card
  intro j hj
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨mem_univ _,cell_single G e S i p q (mem_filter.mp hq).2⟩

end
end Astra.Finite.Fixed
