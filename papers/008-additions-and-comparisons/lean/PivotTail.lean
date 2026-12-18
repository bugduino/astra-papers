import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
A support tail estimate for causal linear gate equations over a field.
W are rows in a code. U are comparison gaps. Z are arbitrarily masked
outputs, required only to vanish off the respective supports of U.
-/
namespace PivotTail
noncomputable section
open Classical Finset Module Submodule

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

def space (K : Type) [Field K] (S : Finset I) : Submodule K (I → K) where
  carrier := {x | ∀ i, i ∉ S → x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi,hy i hi]
  zero_mem' := by intro i hi; rfl
  smul_mem' := by
    intro a x hx i hi
    simp [hx i hi]

omit [Fintype I] [DecidableEq I] in
lemma space_mono (K : Type) [Field K] {A B : Finset I} (h : A ⊆ B) :
    space K A ≤ space K B := by
  intro x hx i hi
  exact hx i (fun ha => hi (h ha))

def SparseFree (C : Submodule K (I → K)) (D : ℕ) :=
  ∀ S : Finset I, S.card < D → C ⊓ space K S = ⊥

omit [DecidableEq I] in
lemma smallPart (C H : Submodule K (I → K)) {D : ℕ} (hC : SparseFree C D)
    {A : Finset I} (ha : A.card < D) :
    finrank K ↥((C ⊔ H) ⊓ space K A) ≤ finrank K H := by
  let V := (C ⊔ H) ⊓ space K A
  have hdis : C ⊓ V = ⊥ := by
    apply bot_unique
    exact (inf_le_inf_left C (show V ≤ space K A from inf_le_right)).trans
      (hC A ha).le
  have hu : C ⊔ V ≤ C ⊔ H := sup_le le_sup_left inf_le_left
  have h := finrank_sup_add_finrank_inf_eq C V
  rw [hdis] at h
  have hle := (Submodule.finrank_mono hu).trans
    (Submodule.finrank_add_le_finrank_add_finrank C H)
  simp at h
  change finrank K V ≤ finrank K H
  omega

omit [DecidableEq I] in
lemma restricted (C H : Submodule K (I → K)) {D : ℕ} (hC : SparseFree C D)
    {A : Finset I} (ha : A.card < D) (hs : C ≤ H ⊔ space K A) :
    finrank K C ≤ finrank K H := by
  have h := finrank_sup_add_finrank_inf_eq C (space K A)
  rw [hC A ha] at h
  simp at h
  have hu : C ⊔ space K A ≤ H ⊔ space K A := sup_le hs le_sup_right
  have hle := (Submodule.finrank_mono hu).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  omega

def seen (S : ℕ → Finset I) (t : ℕ) : ℕ → Finset I
  | 0 => ∅
  | i+1 => if (S i).card ≤ t then seen S t i ∪ S i else seen S t i

omit [Fintype I] in
lemma inside {S : ℕ → Finset I} {t i j : ℕ} (h : j < i)
    (ht : (S j).card ≤ t) : S j ⊆ seen S t i := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [seen]
    by_cases hj : j = i
    · subst j
      rw [if_pos ht]
      exact subset_union_right
    have hs := ih (by omega)
    split
    · exact hs.trans subset_union_left
    · exact hs

lemma grow (V : Submodule K (I → K)) {A B : Finset I}
    {v : I → K} (hv : v ∈ V) (hs : v ∈ space K (A ∪ B))
    (hf : v ∉ space K A) :
    finrank K ↥(V ⊓ space K A) < finrank K ↥(V ⊓ space K (A ∪ B)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_iff_le_not_le.mpr ⟨inf_le_inf_left V (space_mono K subset_union_left), ?_⟩
  intro h
  exact hf ((h (show v ∈ V ⊓ space K (A ∪ B) from ⟨hv,hs⟩)).2)

def rows (W : ℕ → I → K) (s : Finset ℕ) : Submodule K (I → K) :=
  span K (W '' (s : Set ℕ))

omit [Fintype I] [DecidableEq I] in
lemma row_in (W : ℕ → I → K) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    W i ∈ rows W s := subset_span ⟨i,hi,rfl⟩

omit [DecidableEq I] in
lemma row_count (W : ℕ → I → K) (s : Finset ℕ) : finrank K (rows W s) ≤ s.card := by
  have h := finrank_span_le_card (R := K) (W '' (s : Set ℕ))
  have he : (W '' (s : Set ℕ)).toFinset = s.image W := by
    ext x; simp
  rw [he] at h
  exact h.trans card_image_le



def heavy (S : ℕ → Finset I) (n t : ℕ) :=
  (range n).filter fun i => t < (S i).card

set_option maxHeartbeats 600000 in
theorem support_tail (W U Z : ℕ → I → K) (S : ℕ → Finset I)
    (a : ℕ → ℕ → K) (n t D : ℕ)
    (eq : ∀ i < n, U i = W i + ∑ j ∈ range i, a i j • Z j)
    (su : ∀ i < n, ∀ x, x ∈ S i ↔ U i x ≠ 0)
    (sz : ∀ i < n, Z i ∈ space K (S i))
    (hC : SparseFree (rows W (range n)) D) :
    finrank K (rows W (range n)) ≤ 2 * (heavy S n t).card ∨
    D ≤ ((heavy S n t).card + 1) * t := by
  let C := rows W (range n)
  let H := rows Z (heavy S n t)
  let h := (heavy S n t).card
  let V := C ⊔ H
  have hc : finrank K H ≤ h := row_count Z _
  have split (i : ℕ) (hi : i < n) :
      ∃ v ∈ H, ∀ x, x ∉ seen S t i → U i x = W i x + v x := by
    let B := (range i).filter fun j => t < (S j).card
    refine ⟨∑ j ∈ B, a i j • Z j, ?_, ?_⟩
    · apply Submodule.sum_mem
      intro j hj
      obtain ⟨hj,hbig⟩ := mem_filter.mp hj
      have hj' : j < n := (mem_range.mp hj).trans hi
      apply H.smul_mem
      exact row_in Z (mem_filter.mpr ⟨mem_range.mpr hj',hbig⟩)
    · intro x hx
      rw [eq i hi,Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      congr 1
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro j hj hj'
      have hsmall : (S j).card ≤ t := le_of_not_gt (fun hl =>
        hj' (mem_filter.mpr ⟨hj,hl⟩))
      have hj' : j < i := mem_range.mp hj
      have hzx : Z j x = 0 := sz j (hj'.trans hi) x
        (fun hs => hx (inside hj' hsmall hs))
      simp [hzx]
  by_cases hlarge : D ≤ (h+1)*t
  · exact Or.inr hlarge
  left
  have small : (h+1)*t < D := Nat.lt_of_not_ge hlarge
  let dim (A : Finset I) := finrank K ↥(V ⊓ space K A)
  have accum (i : ℕ) (hi : i ≤ n) :
      (seen S t i).card < D ∧
      (seen S t i).card ≤ dim (seen S t i) * t := by
    induction i with
    | zero => simp [seen,show 0 < D by omega]
    | succ i ih =>
      have hi' : i < n := hi
      obtain ⟨hc0,hc1⟩ := ih hi'.le
      by_cases hsm : (S i).card ≤ t
      · have step : seen S t (i+1) = seen S t i ∪ S i := by rw [seen, if_pos hsm]
        rw [step]
        have hcap : finrank K ↥(V ⊓ space K (seen S t i)) ≤ h :=
          (smallPart C H hC hc0).trans hc
        have hsum : (seen S t i ∪ S i).card ≤
            (finrank K ↥(V ⊓ space K (seen S t i)) + 1)*t := by
          rw [Nat.add_mul,one_mul]
          exact (card_union_le _ _).trans (Nat.add_le_add hc1 hsm)
        refine ⟨hsum.trans_lt ((Nat.mul_le_mul_right t
          (Nat.add_le_add_right hcap 1)).trans_lt small),?_⟩
        by_cases hsub : S i ⊆ seen S t i
        · rw [union_eq_left.mpr hsub]; exact hc1
        obtain ⟨x,hx,hx'⟩ := not_subset.mp hsub
        obtain ⟨v,hv,he⟩ := split i hi'
        have hv1 : W i + v ∈ V :=
          mem_sup.mpr ⟨_,row_in _ (mem_range.mpr hi'),_,hv,rfl⟩
        have hv2 : W i + v ∈ space K (seen S t i ∪ S i) := by
          intro y hy
          rw [Pi.add_apply,← he y (fun h1 => hy (mem_union_left _ h1))]
          exact of_not_not (fun hn => hy (mem_union_right _ ((su i hi' y).mpr hn)))
        have hv3 : W i + v ∉ space K (seen S t i) := by
          intro hv4
          apply (su i hi' x).mp hx
          rw [he x hx']
          exact hv4 x hx'
        have gr := grow V (A := seen S t i) (B := S i) hv1 hv2 hv3
        exact hsum.trans (Nat.mul_le_mul_right t gr)
      · have step : seen S t (i+1) = seen S t i := by rw [seen, if_neg hsm]
        rw [step]
        exact ⟨hc0,hc1⟩
  have ha := (accum n le_rfl).1
  let J := H ⊔ rows W (heavy S n t)
  have hc' : finrank K J ≤ 2*h := by
    rw [two_mul]
    exact (finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add hc (row_count W _))
  refine (restricted C J hC ha ?_).trans hc'
  change span K _ ≤ _
  apply span_le.mpr
  rintro w ⟨i,hi,rfl⟩
  have hi' : i < n := mem_range.mp hi
  obtain ⟨v,hv,he⟩ := split i hi'
  by_cases hsm : (S i).card ≤ t
  · have hs : W i + v ∈ space K (seen S t n) := by
      intro x hx
      have hix : x ∉ seen S t i := by
        intro hin
        have mono (l : ℕ) (hl : i ≤ l) : x ∈ seen S t l := by
          induction l,hl using Nat.le_induction with
          | base => exact hin
          | succ l _ ih =>
            rw [seen]; split
            · exact mem_union_left _ ih
            · exact ih
        exact hx (mono n hi'.le)
      rw [Pi.add_apply, ← he x hix]
      exact of_not_not (fun hne => hx (inside hi' hsm ((su i hi' x).mpr hne)))
    exact mem_sup.mpr ⟨-v,mem_sup_left (H.neg_mem hv),W i + v,hs,by ext q; simp [add_comm]⟩
  · have hm : i ∈ heavy S n t := mem_filter.mpr ⟨hi, Nat.lt_of_not_ge hsm⟩
    exact mem_sup_left (mem_sup_right (row_in W hm))
end
end PivotTail
#print axioms PivotTail.support_tail
