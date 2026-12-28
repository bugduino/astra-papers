import SparseAvoid

/-! Degree gaps and the matching of residual sets, with explicit
integer constants. The selection is indexed even when sets coincide. -/
namespace Sparse
open Finset
variable {V : Type*} [DecidableEq V] {u Q : ℕ}

omit [DecidableEq V] in
theorem gap_at (hq : 1 < Q) (E : Finset V) (he : E.card ≤ u) (d : V → ℕ) :
    ∃ j ∈ range (u+1), ∀ i ∈ E, d i < Q^j ∨ Q^(j+1) ≤ d i := by
  by_contra! h
  have hh (j) (hj : j ∈ range (u+1)) :
      ∃ i, i ∈ E ∧ Q^j ≤ d i ∧ d i < Q^(j+1) := h j hj
  classical
  by_cases hn : Nonempty V
  · have hf (j : ℕ) : ∃ i : V, j ∈ range (u+1) → i ∈ E ∧ Q^j ≤ d i ∧ d i < Q^(j+1) := by
      by_cases hj : j ∈ range (u+1)
      · obtain ⟨i,hi⟩ := hh j hj
        exact ⟨i,fun _ => hi⟩
      · exact ⟨Classical.choice hn,fun h => False.elim (hj h)⟩
    choose f hf using hf
    obtain ⟨j,hj,k,hk,hne,heq⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to (s:=range (u+1)) (t:=E) (f:=f)
        (by rw [card_range]; omega) (fun j hj => (hf j hj).1)
    have h1 := (hf j hj).2
    have h2 := (hf k hk).2
    rw [heq] at h1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (not_lt_of_ge ((pow_le_pow_right₀ hq.le hlt).trans h2.1)) h1.2
    · exact (not_lt_of_ge ((pow_le_pow_right₀ hq.le hlt).trans h1.1)) h2.2
  · obtain ⟨i,_⟩ := hh 0 (by simp)
    exact hn ⟨i⟩

def degree (M : Finset V) (E : V → Finset V) (i : V) :=
  (M.filter fun v => i ∈ E v).card

theorem gaps (hq : 1 < Q) (M : Finset V) (E : V → Finset V)
    (he : ∀ v ∈ M, (E v).card ≤ u) :
    ∃ j : ℕ, j ≤ u ∧ ∃ N ⊆ M, M.card ≤ (u+1) * N.card ∧
      ∀ v ∈ N, ∀ i ∈ E v, degree M E i < Q^j ∨ Q^(j+1) ≤ degree M E i := by
  let d := degree M E
  let S := fun j : ℕ => M.filter (fun v => ∀ i ∈ E v, d i < Q^j ∨ Q^(j+1) ≤ d i)
  let J := range (u+1)
  have hc : M ⊆ J.biUnion S := by
    intro v hv
    obtain ⟨j,hj,h⟩ := gap_at hq (E v) (he v hv) d
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hv,h⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image J (fun j => (S j).card) (by simp [J])
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),S j,filter_subset _ _,?_,
    fun v hv => (mem_filter.mp hv).2⟩
  have hh := (card_le_card hc).trans (card_biUnion_le.trans
    (sum_le_card_nsmul J (fun i => (S i).card) _ hmax))
  simpa [J] using hh

def Separated (N : Finset V) (F : V → Finset V) :=
  ∀ v ∈ N, ∀ w ∈ N, v ≠ w → Disjoint (F v) (F w)

theorem greedy_pack (N : Finset V) (F : V → Finset V) (B : ℕ)
    (he : ∀ v ∈ N, (F v).Nonempty ∧ (F v).card ≤ u)
    (hd : ∀ i, degree N F i ≤ B) :
    ∃ J ⊆ N, Separated J F ∧ N.card ≤ J.card*u*B := by
  classical
  let S := N.powerset.filter (fun J => Separated J F)
  have hn : S.Nonempty := ⟨∅,by simp [S,Separated]⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image S Finset.card hn
  obtain ⟨hs,hsep⟩ := mem_filter.mp hJ
  have hsub := mem_powerset.mp hs
  let G := fun i => N.filter (fun v => i ∈ F v)
  have hc : N ⊆ (J.biUnion F).biUnion G := by
    intro v hv
    by_cases h : v ∈ J
    · obtain ⟨i,hi⟩ := (he v hv).1
      exact mem_biUnion.mpr ⟨i,mem_biUnion.mpr ⟨v,h,hi⟩,mem_filter.mpr ⟨hv,hi⟩⟩
    by_contra hn
    have hh (w) (hw : w ∈ J) : Disjoint (F v) (F w) :=
      disjoint_left.mpr fun i hi hi' =>
        hn (mem_biUnion.mpr ⟨i,mem_biUnion.mpr ⟨w,hw,hi'⟩,mem_filter.mpr ⟨hv,hi⟩⟩)
    have hs' : insert v J ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hv,hsub⟩),?_⟩
      intro a ha b hb hne
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · contradiction
      · exact hh _ hb'
      · exact (hh _ ha').symm
      · exact hsep _ ha' _ hb' hne
    have hh' := hmax _ hs'
    rw [card_insert_of_not_mem h] at hh'
    omega
  refine ⟨J,hsub,hsep,?_⟩
  have h1 := (card_le_card hc).trans (card_biUnion_le.trans
    (sum_le_card_nsmul (J.biUnion F) (fun i => (G i).card) B (fun i _ => hd i)))
  have h2 : (J.biUnion F).card ≤ J.card*u := by
    simpa using card_biUnion_le.trans (sum_le_card_nsmul J (fun v => (F v).card) u
      (fun v hv => (he v (hsub hv)).2))
  exact h1.trans (Nat.mul_le_mul_right _ h2)

variable [Fintype V]

theorem heavy_bound (M : Finset V) (E : V → Finset V)
    (he : ∀ v ∈ M, (E v).card ≤ u) (b : ℕ) :
    (univ.filter (fun i => b ≤ degree M E i)).card * b ≤ M.card * u := by
  let T := univ.filter (fun i => b ≤ degree M E i)
  calc
    _ = ∑ _ ∈ T, b := by simp [T]
    _ ≤ ∑ i ∈ T, degree M E i := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i, degree M E i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
    _ = ∑ v ∈ M, (E v).card := by
      unfold degree
      simp only [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter,filter_mem_eq_inter,univ_inter]
    _ ≤ _ := sum_le_card_nsmul _ _ _ he

theorem gapmatch (hq : 1 < Q) (M K : Finset V) (E : V → Finset V)
    (he : ∀ v ∈ M, v ∉ K ∧ v ∈ E v ∧ E v ⊆ insert v K ∧ (E v).card ≤ u) :
    ∃ T ⊆ K, ∃ J ⊆ M, Separated J (fun v => E v \ T) ∧
      T.card * Q ≤ u^2*(u+1)*J.card ∧
      M.card ≤ u*(u+1)*Q^u*J.card := by
  have hs : ∀ v ∈ M, (E v).card ≤ u := fun v hv => (he v hv).2.2.2
  obtain ⟨j,hj,N,hN,hc,hgap⟩ := gaps hq M E hs
  let B := Q^j
  let T := univ.filter (fun i => Q^(j+1) ≤ degree M E i)
  have ht : T ⊆ K := by
    intro i hi
    by_contra h
    have hdeg : degree M E i ≤ 1 := by
      refine le_trans (card_le_card (t:={i}) ?_) (by simp)
      intro v hv
      obtain ⟨hvm,hvi⟩ := mem_filter.mp hv
      exact mem_singleton.mpr ((mem_insert.mp ((he _ hvm).2.2.1 hvi)).resolve_right h).symm
    have hpow : Q ≤ Q^(j+1) := by simpa using pow_le_pow_right₀ hq.le (show 1 ≤ j+1 by omega)
    exact (not_le_of_gt hq) (hpow.trans ((mem_filter.mp hi).2.trans hdeg))
  let F (v) := E v \ T
  have hf (v) (hv : v ∈ N) : (F v).Nonempty ∧ (F v).card ≤ u := by
    obtain ⟨hn,hv',_,hs'⟩ := he v (hN hv)
    exact ⟨⟨v,mem_sdiff.mpr ⟨hv',fun h => hn (ht h)⟩⟩,(card_le_card sdiff_subset).trans hs'⟩
  have hd (i) : degree N F i ≤ B := by
    by_cases h : ∃ v ∈ N, i ∈ F v
    · obtain ⟨v,hv,hi⟩ := h
      obtain ⟨hvi,hT⟩ := mem_sdiff.mp hi
      have hh := (hgap v hv i hvi).resolve_right (fun h => hT (mem_filter.mpr ⟨mem_univ _,h⟩))
      apply le_trans _ hh.le
      exact card_le_card fun w hw =>
        mem_filter.mpr ⟨hN (mem_filter.mp hw).1,(mem_sdiff.mp (mem_filter.mp hw).2).1⟩
    · have h' (v) (hv : v ∈ N) : i ∉ F v := fun hi => h ⟨v,hv,hi⟩
      simp [degree,filter_eq_empty_iff.mpr h']
  obtain ⟨J,hJ,hsep,hcard⟩ := greedy_pack N F B hf hd
  refine ⟨T,ht,J,hJ.trans hN,hsep,?_,?_⟩
  · have hheavy : T.card * (B*Q) ≤ M.card*u := by
      simpa only [B,pow_succ,T] using heavy_bound M E hs (Q^(j+1))
    have hb : 0 < B := pow_pos (by omega : 0 < Q) _
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = T.card * (B*Q) := by ring
      _ ≤ ((u+1)*(J.card*u*B))*u := hheavy.trans
        (Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_left _ hcard)))
      _ = _ := by ring
  · calc
      _ ≤ (u+1)*(J.card*u*B) := hc.trans (Nat.mul_le_mul_left _ hcard)
      _ = u*(u+1)*B*J.card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow_right₀ hq.le hj))

end Sparse
