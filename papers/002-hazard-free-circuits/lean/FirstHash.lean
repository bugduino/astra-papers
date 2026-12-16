import Recolor
import Toeplitz
import Mathlib.FieldTheory.Finite.GaloisField

/-!
The initial reduction in §5 of Study 002. Polynomial evaluation over a
binary extension field is followed by a Toeplitz map. The two public
choices are made from one family fixed for all distinguished subsets.
-/
namespace Hazard.Hash
noncomputable section
open Classical Finset Polynomial

variable {K P : Type} [Field K] [Fintype K] {L w : ℕ}

def namePoly (K : Type) [Field K] (s : Finset (Fin L)) : K[X] :=
  ∑ i ∈ s, X ^ i.val

omit [Fintype K] in
theorem name_bit (s : Finset (Fin L)) (i : Fin L) :
    (namePoly K s).coeff i.val = if i ∈ s then 1 else 0 := by
  rw [namePoly,finset_sum_coeff]
  simp [coeff_X_pow,Fin.val_inj]

theorem name_inj (K : Type) [Field K] (L : ℕ) :
    Function.Injective (namePoly (L := L) K) := by
  intro s t e
  ext i
  have h := congrArg (fun p : K[X] => p.coeff i.val) e
  simp only [name_bit] at h
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

omit [Fintype K] in
theorem name_bound (s : Finset (Fin L)) :
    (namePoly K s).natDegree ≤ L-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_X_pow]
  omega

theorem eval_inj (enc : P ↪ Finset (Fin L)) (S : Finset P) (size : S.card ≤ w)
    (room : w^2 * L < Fintype.card K) :
    ∃ t : K, Set.InjOn (fun i => (namePoly K (enc i)).eval t) (S : Set P) := by
  let p := fun i => namePoly K (enc i)
  have bound := Recolor.bad_card p id S (L-1) (fun i => name_bound (enc i))
    (fun _ _ h e => h (enc.injective (name_inj K L e)))
  have count : S.card.choose 2 ≤ w^2 := by
    refine (Nat.choose_le_choose 2 size).trans ?_
    rw [Nat.choose_two_right,sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have small : (Recolor.bad p id S).card < Fintype.card K :=
    lt_of_le_of_lt (bound.trans (Nat.mul_le_mul count (Nat.sub_le _ _))) room
  have good : ∃ t, t ∉ Recolor.bad p id S := by
    by_contra! h
    have sub : univ ⊆ Recolor.bad p id S := fun t _ => h t
    exact (Nat.not_le.mpr small) (by simpa only [card_univ] using card_le_card sub)
  obtain ⟨t,ht⟩ := good
  refine ⟨t,?_⟩
  intro i hi j hj he
  apply Classical.byContradiction
  intro ne
  exact ht (mem_filter.mpr ⟨mem_univ _,i,hi,j,hj,ne,he⟩)

/-- Fields of all the sizes used here exist. This is separate from the
cost of generating and operating on a representation of each field. -/
theorem binary_field_size (u : ℕ) (hu : 0 < u) :
    ∃ r : ℕ, u < Nat.card (GaloisField 2 (r+1)) ∧
      Nat.card (GaloisField 2 (r+1)) = 2^(r+1) ∧ 2^(r+1) ≤ 2*u := by
  obtain ⟨r,lo,hi⟩ := width (u+1) (by omega)
  refine ⟨r,?_⟩
  rw [GaloisField.card 2 _ (by omega),pow_succ]
  rw [pow_succ] at hi
  omega

/-- The first compression, including its polynomial number of choices.
L need only be large enough for an injective input naming. -/
theorem first_hash (P : Type) [Fintype P] (L w : ℕ)
    (bits : Fintype.card P ≤ 2^L) (lp : 0 < L) (wp : 0 < w) :
    ∃ (b : ℕ) (H : Finset (P → Fin (2^b))),
      (2*w^2 ≤ 2^b ∧ 2^b < 4*w^2) ∧
      H.card ≤ (2*(w^2*L))^2 * (4*w^2) ∧
      ∀ S : Finset P, S.card ≤ w → ∃ h ∈ H, Set.InjOn h (S : Set P) := by
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Finset (Fin L)) by
      rwa [Fintype.card_finset,Fintype.card_fin])
  have wp' : 0 < w^2 * L := Nat.mul_pos (Nat.pow_pos wp) lp
  obtain ⟨r,lo,he,hi⟩ := binary_field_size _ wp'
  let K := GaloisField 2 (r+1)
  letI : Fintype K := Fintype.ofFinite K
  have room : w^2 * L < Fintype.card K := by rwa [← Nat.card_eq_fintype_card]
  have bound : Fintype.card K ≤ 2*(w^2*L) := by
    rw [← Nat.card_eq_fintype_card,he]
    exact hi
  obtain ⟨a,b,c,num,_,range',seedCount,compresses⟩ :=
    compress_family K w (lt_of_le_of_lt wp' room) wp
  let evalAt (t : K) (i : P) := (namePoly K (enc i)).eval t
  let build (z : K × Bits (a+b)) (i : P) :=
    num (toeplitz z.2 (c (evalAt z.1 i)))
  refine ⟨b,univ.image build,range',?_,?_⟩
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_prod,sq (2*(w^2*L)),mul_assoc]
    exact Nat.mul_le_mul bound
      (seedCount.le.trans (Nat.mul_le_mul_right _ bound))
  · intro S size
    obtain ⟨t,inj⟩ := eval_inj enc S size room
    obtain ⟨s,inj'⟩ := compresses (S.image (evalAt t)) (card_image_le.trans size)
    refine ⟨build (t,s),mem_image_of_mem _ (mem_univ _),?_⟩
    intro x hx y hy he'
    exact inj hx hy (inj' (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he')

#print axioms eval_inj
#print axioms binary_field_size
#print axioms first_hash

end
end Hazard.Hash
