import FragMixedDecode
import FragMixedCost

/-! The minimization rule and the decoder list. -/
noncomputable section
namespace Frag.Mixed
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {μ : X → ℝ}
  {F : X → Parts V} {r s : ℝ} {K j : ℕ}

structure Family (r s : ℝ) (j : ℕ) (μ : X → ℝ) (F : X → Parts V) : Prop where
  nn : ∀ i, 0 ≤ μ i
  val : ∀ i, 0 < μ i → Valid (F i)
  size : ∀ i, 0 < μ i → (F i).card ≤ j
  cap : ∀ D : Parts V, Valid D →
    mass μ (fun i => D ⊆ F i) ≤ ∏ e ∈ D, price r s e

def Minimal (μ : X → ℝ) (F : X → Parts V) (x : X) (Z : Finset V) (y : X) :=
  0 < μ y ∧ missed (F y) Z ⊆ F x ∧
  ∀ i, 0 < μ i → missed (F i) Z ⊆ F x → (missed (F y) Z).card ≤ (missed (F i) Z).card

omit [Fintype V] in
lemma minimizing (μ : X → ℝ) (F : X → Parts V) (x : X) (Z : Finset V) (hx : 0 < μ x) :
    ∃ y, Minimal μ F x Z y := by
  let S := univ.filter (fun y => 0 < μ y ∧ missed (F y) Z ⊆ F x)
  obtain ⟨y,hy,hmin⟩ := S.exists_min_image (fun y => (missed (F y) Z).card)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx,missed_sub _ _⟩⟩
  exact ⟨y,(mem_filter.mp hy).2.1,(mem_filter.mp hy).2.2,fun i hi hs =>
    hmin i (mem_filter.mpr ⟨mem_univ _,hi,hs⟩)⟩

def choose (μ : X → ℝ) (F : X → Parts V) (x : X) (Z : Finset V) :=
  if h : 0 < μ x then Classical.choose (minimizing μ F x Z h) else x

def res (μ : X → ℝ) (F : X → Parts V) (x : X) (Z : Finset V) :=
  missed (F (choose μ F x Z)) Z

omit [Fintype V] in
lemma choose_spec {x : X} (hx : 0 < μ x) (F : X → Parts V) (Z : Finset V) :
    Minimal μ F x Z (choose μ F x Z) := by
  rw [choose,dif_pos hx]
  exact Classical.choose_spec (minimizing μ F x Z hx)

def decode (μ : X → ℝ) (F : X → Parts V) (χ : V → Color K) (U : Finset V) :=
  if h : ∃ i, 0 < μ i ∧ Legal χ U (F i) then F (Classical.choose h) else ∅

omit [Fintype V] [DecidableEq V] in
lemma decoder_size (h : Family r s j μ F) (χ : V → Color K) (U : Finset V) :
    (decode μ F χ U).card ≤ j := by
  unfold decode
  split
  · rename_i h'
    exact h.size _ (Classical.choose_spec h').1
  · simp

omit [Fintype V] in
lemma decoder_list (h : Family r s j μ F) {x : X} (hx : 0 < μ x) {χ : V → Color K}
    {Z : Finset V} (he : Encoded K (F (choose μ F x Z)) (res μ F x Z) χ) :
    res μ F x Z ∈ (decode μ F χ (Z ∪ verts (res μ F x Z))).powerset := by
  have hc := choose_spec hx F Z
  have hh : ∃ i, 0 < μ i ∧ Legal χ (Z ∪ verts (res μ F x Z)) (F i) :=
    ⟨_,hc.1,legal_self (h.val _ hc.1) he⟩
  rw [decode,dif_pos hh,mem_powerset]
  obtain ⟨hi,hl⟩ := Classical.choose_spec hh
  have hs := recover_missed (h.val _ hc.1) (h.val _ hi) he hl
  have heq := eq_of_subset_of_card_le hs (hc.2.2 _ hi (hs.trans hc.2.1))
  exact Subset.trans (show res μ F x Z ⊆ missed (F (Classical.choose hh)) Z from heq.ge) (missed_sub _ _)

def keep (μ : X → ℝ) (F : X → Parts V) (j : ℕ) (Z : Finset V) (x : X) :=
  if (res μ F x Z).card ≤ j/2 then μ x else 0

omit [Fintype V] in
lemma keep_pos {Z : Finset V} {x : X} (hx : 0 < keep μ F j Z x) :
    0 < μ x ∧ (res μ F x Z).card ≤ j/2 := by
  unfold keep at hx
  split at hx
  · exact ⟨hx,by assumption⟩
  · exact (lt_irrefl _ hx).elim

omit [Fintype V] in
lemma Family.next (h : Family r s j μ F) (Z : Finset V) :
    Family r s (j/2) (keep μ F j Z) (fun x => res μ F x Z) := by
  have hn (i : X) : 0 ≤ keep μ F j Z i := by unfold keep; split <;> simp [h.nn]
  refine ⟨hn, ?_,fun _ hi => (keep_pos hi).2,?_⟩
  · intro i hi
    have hx := (keep_pos hi).1
    exact (h.val _ hx).sub (choose_spec hx F Z).2.1
  · intro D hv
    refine le_trans (mass_subset hn (Q := fun i => D ⊆ F i)
      (fun i hi hd => hd.trans (choose_spec (keep_pos hi).1 F Z).2.1)) ?_
    refine le_trans (sum_le_sum fun i _ => ?_) (h.cap D hv)
    unfold keep
    split_ifs <;> simp [h.nn]

end Frag.Mixed
