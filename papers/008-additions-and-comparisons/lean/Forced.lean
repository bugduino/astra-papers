import Uniform
import MarkCount
namespace Astra
noncomputable section
open Classical Finset
variable {J K X σ : Type} [Fintype J] [Fintype K] [Fintype X] [Fintype σ]
  {h : ℕ}

def Forced (T : Finset (J × K)) (S : Finset J) (s : J → K) :=
  ∀ j ∈ S, ∀ k, (j,k) ∉ T ↔ k = s j

lemma force_count [Nonempty K] (T : Finset (J × K)) (S : Finset J) :
    (univ.filter fun s => h ≤ S.card ∧ Forced T S s).card ≤
      Fintype.card K ^ (Fintype.card J - h) := by
  by_cases hh : h ≤ S.card
  · let B := univ.filter fun s => h ≤ S.card ∧ Forced T S s
    let f : B → ({j // j ∉ S} → K) := fun s j => s.val j.val
    have hi : Function.Injective f := by
      intro s t e
      apply Subtype.ext
      funext j
      by_cases hj : j ∈ S
      · exact ((mem_filter.mp t.property).2.2 _ hj _).mp
          (((mem_filter.mp s.property).2.2 _ hj _).mpr rfl)
      · exact congrFun e ⟨j,hj⟩
    have hc := Fintype.card_le_of_injective f hi
    rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_subtype_compl,
      Fintype.card_coe] at hc
    exact hc.trans (Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le_sub_left hh _))
  · simp [hh]

def Selected (P : X → Poly σ) (x : J × K → X) (h : ℕ) (s : J → K) :=
  ∃ A ∈ polyClass P, ∃ S : Finset J, h ≤ S.card ∧ Forced (traceSet A x) S s

theorem selected_count [Nonempty K] (P : X → Poly σ) (x : J × K → X)
    {D : ℕ} (hD : ∀ i, (P i).totalDegree ≤ D) :
    (univ.filter (Selected P x h)).card ≤
      ((Fintype.card (J × K) * D + 1)^Fintype.card σ * 2^Fintype.card J)
       * Fintype.card K ^ (Fintype.card J - h) := by
  letI : DecidableEq (J × K) := Classical.typeDecidableEq _
  let T := (polyClass P).image (fun A => traceSet A x)
  let F (a : Finset (J × K) × Finset J) :=
    univ.filter fun s => h ≤ a.2.card ∧ Forced a.1 a.2 s
  have hs : (univ.filter (Selected P x h)) ⊆ (T ×ˢ univ).biUnion F := by
    intro s h'
    obtain ⟨A,hA,S,hS,hf⟩ := (mem_filter.mp h').2
    exact mem_biUnion.mpr ⟨(traceSet A x,S),mem_product.mpr ⟨mem_image_of_mem _ hA,mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _,hS,hf⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul _ _ _ (fun a _ => force_count (h:=h) a.1 a.2)).trans ?_
  rw [smul_eq_mul,card_product,card_univ,Fintype.card_finset]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact poly_trace P x hD

def shuffle (s : J → K) (p : (J → X) × (J × K → X)) : (J → X) × (J × K → X) :=
  (fun j => p.2 (j,s j),fun a => if a.2 = s a.1 then p.1 a.1 else p.2 a)

lemma shuffle_twice (s : J → K) : Function.Involutive (shuffle (X:=X) s) := by
  rintro ⟨x,y⟩
  apply Prod.ext
  · funext j
    simp [shuffle]
  · funext a
    by_cases h : a.2 = s a.1
    · obtain ⟨j,k⟩ := a
      change k = s j at h
      subst k
      simp [shuffle]
    · simp [shuffle,h]

lemma selected_of_visits {P : X → Poly σ} (s : J → K)
    {A : Finset X} (ha : A ∈ polyClass P) {y : J → X} {x : J × K → X}
    (hy : 2*h ≤ visits A y) (hx : visits A x < h) :
    Selected P (shuffle s (y,x)).2 h s := by
  let I := univ.filter fun j => y j ∈ A
  let B := univ.filter fun a => x a ∈ A
  let S := I \ B.image Prod.fst
  refine ⟨A,ha,S,?_,?_⟩
  · have hb : (B.image Prod.fst).card ≤ B.card := card_image_le
    have hh := card_le_card (show I ⊆ S ∪ B.image Prod.fst by
      intro i hi
      by_cases h' : i ∈ B.image Prod.fst
      · exact mem_union_right _ h'
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h'⟩))
    have hc := hh.trans (card_union_le _ _)
    change 2*h ≤ I.card at hy
    change B.card < h at hx
    omega
  · intro j hj k
    obtain ⟨hi,hb⟩ := mem_sdiff.mp hj
    have h1 := (mem_filter.mp hi).2
    have h2 : x (j,k) ∉ A := fun hn => hb (mem_image.mpr
      ⟨(j,k),mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩)
    by_cases he : k = s j <;> simp [traceSet,shuffle,h1,he,h2]

#print axioms selected_count
end
end Astra
