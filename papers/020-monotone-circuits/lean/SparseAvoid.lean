import SparseLaw

/-! Local projection bounds imply exponentially small avoidance of a
matching, by exposing the first zero on each member. -/
noncomputable section
namespace Sparse
open Finset
variable {Ω V : Type*} [DecidableEq V]
  (P : Law Ω) (Y : Ω → Finset V)

def cylinder (X Z : Finset V) (i : Ω) : Prop := X ⊆ Y i ∧ Disjoint Z (Y i)

/-- Equivalent to specifying any word on any set of coordinates. -/
def LocalCap (z : ℝ) : Prop :=
  ∀ X Z, Disjoint X Z → P.prob (cylinder Y X Z) ≤ z ^ (X.card + Z.card)

def avoid (M : Finset (Finset V)) (i : Ω) : Prop := ∀ E ∈ M, ¬ E ⊆ Y i

def Matching (u : ℕ) (M : Finset (Finset V)) : Prop :=
  (∀ E ∈ M, E.Nonempty ∧ E.card ≤ u) ∧
  ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F

def geo (z : ℝ) (u : ℕ) := ∑ j ∈ range u, z^(j+1)

theorem geo_succ (z : ℝ) (u : ℕ) :
    geo z (u+1) = z + z * geo z u := by
  unfold geo
  rw [sum_range_succ',mul_sum]
  simp only [pow_succ', pow_one]
  ring

theorem geo_mono {z : ℝ} (hz : 0 ≤ z) {n m : ℕ} (h : n ≤ m) : geo z n ≤ geo z m :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => pow_nonneg hz _

theorem Law.prob_mono {α : Type*} (μ : Law α) {A B : α → Prop}
    (h : ∀ i, A i → B i) : μ.prob A ≤ μ.prob B := by
  classical
  unfold prob
  apply μ.mono
  intro i
  by_cases ha : A i
  · simp [ha,h i ha]
  · simp only [if_neg ha]
    split <;> norm_num

theorem Law.prob_union {α : Type*} (μ : Law α) {A B C : α → Prop}
    (h : ∀ i, A i → B i ∨ C i) : μ.prob A ≤ μ.prob B + μ.prob C := by
  classical
  unfold prob
  rw [← μ.add]
  apply μ.mono
  intro i
  by_cases ha : A i
  · rcases h i ha with hb | hc
    · simp only [ha,hb,if_true]; split <;> norm_num
    · simp only [ha,hc,if_true]; split <;> norm_num
  · simp only [if_neg ha]; split <;> split <;> norm_num

/-- A fixed matching can be avoided while other disjoint bits are
prescribed, with the extra cylinder cost. -/
theorem avoid_and {z : ℝ} (hz : 0 ≤ z) (hc : LocalCap P Y z)
    (u : ℕ) (M : Finset (Finset V)) (hm : Matching u M)
    (X Z : Finset V) (hxz : Disjoint X Z)
    (hd : ∀ E ∈ M, Disjoint E X ∧ Disjoint E Z) :
    P.prob (fun i => cylinder Y X Z i ∧ avoid Y M i) ≤
      z ^ (X.card + Z.card) * geo z u ^ M.card := by
  classical
  induction M using Finset.induction_on generalizing X Z with
  | empty => simpa [avoid] using hc X Z hxz
  | @insert E M he ih =>
    have hM : Matching u M := by
      exact ⟨fun F hf => hm.1 F (mem_insert_of_mem hf),
        fun F hf G hg => hm.2 F (mem_insert_of_mem hf) G (mem_insert_of_mem hg)⟩
    have hE := hd E (mem_insert_self _ _)
    have hEM (F) (hf : F ∈ M) : Disjoint F E :=
      hm.2 F (mem_insert_of_mem hf) E (mem_insert_self _ _) (by rintro rfl; contradiction)
    have hde (F) (hf : F ∈ M) := hd F (mem_insert_of_mem hf)
    have hsize := (hm.1 E (mem_insert_self _ _)).2
    rw [card_insert_of_not_mem he,pow_succ',← mul_assoc]
    refine le_trans (b := z ^ (X.card + Z.card) * geo z E.card * geo z u ^ M.card)
      ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (geo_mono hz hsize) (pow_nonneg hz _))
        (pow_nonneg (sum_nonneg fun _ _ => pow_nonneg hz _) _))
    clear hsize hm hd he
    induction E using Finset.induction_on generalizing X Z with
    | empty =>
      simp [avoid,Law.prob,geo,P.const]
    | @insert v E hv ihE =>
      have hdx : v ∉ X := (disjoint_insert_left.mp hE.1).1
      have hdz : v ∉ Z := (disjoint_insert_left.mp hE.2).1
      have hdv (F) (hf : F ∈ M) : v ∉ F := (disjoint_insert_right.mp (hEM F hf)).1
      have hdE (F) (hf : F ∈ M) := (disjoint_insert_right.mp (hEM F hf)).2
      have h0 := ih hM X (insert v Z) (disjoint_insert_right.mpr ⟨hdx,hxz⟩)
        (fun F hf => ⟨(hde F hf).1,disjoint_insert_right.mpr ⟨hdv F hf,(hde F hf).2⟩⟩)
      have h1 := ihE (insert v X) Z (disjoint_insert_left.mpr ⟨hdz,hxz⟩)
      have he' : Disjoint E (insert v X) ∧ Disjoint E Z :=
        ⟨disjoint_insert_right.mpr ⟨hv,(disjoint_insert_left.mp hE.1).2⟩,
          (disjoint_insert_left.mp hE.2).2⟩
      specialize h1 he' hdE (fun F hf =>
        ⟨disjoint_insert_right.mpr ⟨hdv F hf,(hde F hf).1⟩,(hde F hf).2⟩)
      refine le_trans (P.prob_union ?_) (le_trans (add_le_add h0 h1) ?_)
      · intro i h
        have hrest : avoid Y M i := fun F hf => h.2 F (mem_insert_of_mem hf)
        by_cases hi : v ∈ Y i
        · right
          refine ⟨⟨insert_subset_iff.mpr ⟨hi,h.1.1⟩,h.1.2⟩,?_⟩
          intro F hf
          rcases mem_insert.mp hf with rfl | hf
          · exact fun hsub => h.2 _ (mem_insert_self _ _) (insert_subset_iff.mpr ⟨hi,hsub⟩)
          · exact hrest F hf
        · exact Or.inl ⟨⟨h.1.1,disjoint_insert_left.mpr ⟨hi,h.1.2⟩⟩,hrest⟩
      · rw [card_insert_of_not_mem hdz,card_insert_of_not_mem hdx,card_insert_of_not_mem hv,
            geo_succ, Nat.add_right_comm X.card 1 Z.card, ← Nat.add_assoc, pow_succ]
        exact le_of_eq (by ring)

theorem avoidmatch {z : ℝ} (hz : 0 ≤ z) (hc : LocalCap P Y z)
    (u : ℕ) (M : Finset (Finset V)) (hm : Matching u M) :
    P.prob (avoid Y M) ≤ geo z u ^ M.card := by
  simpa [cylinder] using avoid_and P Y hz hc u M hm ∅ ∅ (by simp) (by simp)

end Sparse
