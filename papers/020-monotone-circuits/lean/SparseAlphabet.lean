import SparseUpper

/-! First disagreements for arbitrary finite alphabets. The prescribed
symbol may vary with the coordinate. -/
noncomputable section
namespace Sparse
open Finset
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] {z : ℝ}

def agrees (w y : V → B) : Finset V := univ.filter (fun i => y i = w i)

def cap (P : Law (V → B)) (z : ℝ) :=
  ∀ (T : Finset V) (w : V → B), P.prob (fun y => ∀ i ∈ T, y i = w i) ≤ z^T.card

def fixes (T : Finset V) (a y : V → B) := ∀ i ∈ T, y i = a i

omit [Fintype V] in
theorem mismatch (P : Law (V → B)) (v : V) (o : B) (T : Finset V) (a : V → B)
    (A : (V → B) → Prop) {e : ℝ}
    (h : ∀ a', P.prob (fun y => fixes (insert v T) a' y ∧ A y) ≤ e) :
    P.prob (fun y => (fixes T a y ∧ A y) ∧ y v ≠ o) ≤
      ((Fintype.card B:ℝ)-1)*e := by
  classical
  let G (j : B) (y : V → B) := fixes (insert v T) (Function.update a v j) y ∧ A y
  have hh : P.prob (fun y => (fixes T a y ∧ A y) ∧ y v ≠ o) ≤
      ∑ j ∈ univ.erase o, P.prob (G j) := by
    unfold Law.prob
    rw [← P.sum]
    apply P.mono
    intro y
    have hn (j) (_ : j ∈ univ.erase o) : 0 ≤ (@ite ℝ (G j y) (Classical.propDecidable _) 1 0) := by
      split <;> norm_num
    split
    · rename_i h'
      have hi : y v ∈ univ.erase o := mem_erase.mpr ⟨h'.2,mem_univ _⟩
      have hg : G (y v) y := by
        refine ⟨fun i hi => ?_,h'.1.2⟩
        by_cases he : i = v
        · subst i; simp
        · rw [Function.update_of_ne he]
          exact h'.1.1 i ((mem_insert.mp hi).resolve_left he)
      simpa only [if_pos hg] using single_le_sum hn hi
    · exact sum_nonneg hn
  refine hh.trans ((sum_le_sum (fun j _ => h (Function.update a v j))).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub
    (Fintype.card_pos_iff.mpr ⟨o⟩),Nat.cast_one]

theorem alphabet_and (P : Law (V → B)) (w : V → B) (hz : 0 ≤ z)
    (D : Finset V) (hc : ∀ (T : Finset V), Disjoint T D → ∀ a, P.prob (fixes T a) ≤ z^T.card)
    (u : ℕ) (M : Finset (Finset V)) (hm : Matching u M)
    (hoff : ∀ E ∈ M, Disjoint E D) (T : Finset V) (a : V → B)
    (hT : Disjoint T D) (hd : ∀ E ∈ M, Disjoint E T) :
    P.prob (fun y => fixes T a y ∧ avoid (agrees w) M y) ≤
      z^T.card * (((Fintype.card B:ℝ)-1)*geo z u)^M.card := by
  classical
  let c := (Fintype.card B:ℝ)-1
  by_cases hn : Nonempty V
  case neg =>
    have he : M = ∅ := eq_empty_of_forall_not_mem fun E h => by
      obtain ⟨i,_⟩ := (hm.1 E h).1
      exact hn ⟨i⟩
    subst M
    simpa [avoid,fixes] using hc T hT a
  have hb : (1:ℝ) ≤ Fintype.card B := by exact_mod_cast (show 1 ≤ Fintype.card B from Fintype.card_pos_iff.mpr ⟨w (Classical.choice hn)⟩)
  have hc' : 0 ≤ c := sub_nonneg.mpr hb
  have hg (j) : 0 ≤ geo z j := sum_nonneg fun _ _ => pow_nonneg hz _
  change _ ≤ z^T.card * (c*geo z u)^M.card
  induction M using Finset.induction_on generalizing T a with
  | empty => simpa [avoid,fixes] using hc T hT a
  | @insert E M he ih =>
    have hM := hm.sub (subset_insert E M)
    have hE := hd E (mem_insert_self _ _)
    have hEM (F) (hf : F ∈ M) : Disjoint F E :=
      hm.2 F (mem_insert_of_mem hf) E (mem_insert_self _ _) (by rintro rfl; contradiction)
    have hde (F) (hf : F ∈ M) := hd F (mem_insert_of_mem hf)
    have hsize := (hm.1 E (mem_insert_self _ _)).2
    rw [card_insert_of_not_mem he,pow_succ',← mul_assoc]
    refine le_trans (b := z^T.card * (c*geo z E.card) * (c*geo z u)^M.card)
      ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (geo_mono hz hsize) hc') (pow_nonneg hz _))
        (pow_nonneg (mul_nonneg hc' (hg _)) _))
    have ho := hoff E (mem_insert_self _ _)
    have hmo (F) (hf : F ∈ M) := hoff F (mem_insert_of_mem hf)
    clear hsize hm hd he hoff
    induction E using Finset.induction_on generalizing T a with
    | empty => simp [avoid,Law.prob,geo,P.const]
    | @insert v E hv ihE =>
      have hdx : v ∉ T := (disjoint_insert_left.mp hE).1
      have hdv (F) (hf : F ∈ M) : v ∉ F := (disjoint_insert_right.mp (hEM F hf)).1
      have hdE (F) (hf : F ∈ M) := (disjoint_insert_right.mp (hEM F hf)).2
      have hnew (F) (hf : F ∈ M) : Disjoint F (insert v T) :=
        disjoint_insert_right.mpr ⟨hdv F hf,hde F hf⟩
      have hTT := disjoint_insert_left.mpr ⟨(disjoint_insert_left.mp ho).1,hT⟩
      have h0 := mismatch P v (w v) T a (avoid (agrees w) M) (fun a' =>
        ih hM hmo (insert v T) a' hTT hnew)
      have h1 := ihE (insert v T) (Function.update a v (w v))
        hTT (disjoint_insert_right.mpr ⟨hv,(disjoint_insert_left.mp hE).2⟩) hdE hnew
          (disjoint_insert_left.mp ho).2
      refine le_trans (P.prob_union ?_) (le_trans (add_le_add h0 h1) ?_)
      · intro y h
        have hrest : avoid (agrees w) M y := fun F hf => h.2 F (mem_insert_of_mem hf)
        by_cases hi : y v = w v
        · right
          refine ⟨fun i hi' => ?_,?_⟩
          · by_cases he : i = v
            · subst i; simp [hi]
            · rw [Function.update_of_ne he]
              exact h.1 i ((mem_insert.mp hi').resolve_left he)
          · intro F hf
            rcases mem_insert.mp hf with rfl | hf
            · exact fun hsub => h.2 _ (mem_insert_self _ _)
                (insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,hsub⟩)
            · exact hrest F hf
        · exact Or.inl ⟨⟨h.1,hrest⟩,hi⟩
      · rw [card_insert_of_not_mem hdx,card_insert_of_not_mem hv,geo_succ,pow_succ]
        unfold c
        exact le_of_eq (by ring)

theorem alphabet_avoid (P : Law (V → B)) (w : V → B) (hz : 0 ≤ z)
    (hc : cap P z) (u : ℕ) :
    Avoids (P.map (agrees w)) (((Fintype.card B:ℝ)-1)*geo z u) u := by
  intro M hm
  have hh := alphabet_and P w hz ∅ (fun T _ => hc T) u M hm (by simp) ∅ w (by simp) (by simp)
  have he : (fun y => fixes ∅ w y ∧ avoid (agrees w) M y) = avoid (agrees w) M :=
    funext fun _ => by simp [fixes]
  rw [he,card_empty,pow_zero,one_mul] at hh
  exact hh

end Sparse
