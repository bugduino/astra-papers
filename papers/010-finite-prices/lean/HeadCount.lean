import Heavy
namespace Astra.Walk
noncomputable section
open Classical Finset
variable {I P : Type} [Fintype I] [Fintype P]
    {n : ℕ} {G : Net I P}

lemma limited {Y : Type} [DecidableEq Y] (S : Finset Y) (A : Fin 10 → Finset Y)
    (pair : ∀ i j, i ≠ j → 500*(A i ∩ A j).card ≤ S.card) :
    5 * ∑ i, (S ∩ A i).card ≤ 6*S.card := by
  let U := fun i => (S ∩ A i).filter fun x => ∀ j, j ≠ i → x ∉ A j
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin 10))) U := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj =>
      (mem_filter.mp hi).2 j (Ne.symm h) (mem_inter.mp (mem_filter.mp hj).1).2
  have hu : ∑ i, (U i).card ≤ S.card := by
    rw [← card_biUnion hd]
    apply card_le_card
    intro x h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (mem_inter.mp (mem_filter.mp hi).1).1
  let V := fun i j => if i = j then ∅ else (A i ∩ A j)
  have he (i) : 500*(S ∩ A i).card ≤ 500*(U i).card + 10*S.card := by
    have hh : S ∩ A i ⊆ U i ∪ univ.biUnion (V i) := by
      intro x hx
      by_cases ok : ∀ j, j ≠ i → x ∉ A j
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,ok⟩)
      push_neg at ok
      obtain ⟨j,hj,h⟩ := ok
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,by
        rw [show V i j = A i ∩ A j by simp [V,Ne.symm hj]]
        exact mem_inter.mpr ⟨(mem_inter.mp hx).2,h⟩⟩)
    have h1 := (card_le_card hh).trans (card_union_le _ _)
    have h2 : 500*(univ.biUnion (V i)).card ≤ 10*S.card := by
      refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
      rw [mul_sum]
      have h3 (j) (_ : j ∈ (univ : Finset (Fin 10))) : 500*(V i j).card ≤ S.card := by
        unfold V; split
        · simp
        · exact pair _ _ ‹i ≠ j›
      simpa using sum_le_sum h3
    omega
  have hf := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hf
  omega

lemma heavy_weight (G : Net I P) (S : Finset (Path I P n)) (j : Fin (n+1)) :
    ∑ i, (if i ∈ heavy G S j then (block G S j i).card else 0) = (S ∩ visits G S j).card := by
  have h := tally G S j (fun x => if x ∈ visits G S j then 1 else 0)
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at h
  rw [show S ∩ visits G S j = S.filter (· ∈ visits G S j) by ext; simp,← h]
  apply sum_congr rfl
  intro i _
  simp [visits,site]

lemma light_visits [Nonempty I] [Nonempty P] (b : Gap G (1/2^80))
    (S : Finset (Path I P 9)) (hs : 2^134*S.card ≤ Fintype.card (Path I P 9)) :
    5 * ∑ j, ∑ i, (if i ∈ heavy G S j then (block G S j i).card else 0) ≤ 6*S.card := by
  simp_rw [heavy_weight]
  refine limited S (visits G S) ?_
  intro i j h
  rcases lt_or_gt_of_ne h with e|e
  · exact pair_few b S hs i j e
  · rw [inter_comm]; exact pair_few b S hs j i e

end
end Astra.Walk
