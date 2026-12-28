import DirectCompress
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Coloring counts for Proposition 2.1, with no probabilistic premises.
Use counting measure on the finite space V → Fin c. Under an arbitrary
condition E invariant under recoloring A, an injection on T extends to
T ∪ A with conditional probability at least c^(-c).
-/
namespace Comparison.Direct
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {D c : ℕ}

private theorem extend (χ : V → Fin c) (T A : Finset V)
    (ht : Set.InjOn χ T) (hsize : (T ∪ A).card ≤ c) :
    ∃ ψ : V → Fin c, Set.InjOn ψ (↑(T ∪ A) : Set V) ∧ ∀ x ∉ A, ψ x = χ x := by
  induction A using Finset.induction_on with
  | empty => exact ⟨χ, by simpa using ht, fun x _ => rfl⟩
  | @insert a A ha ih =>
    rw [union_insert] at hsize ⊢
    obtain ⟨ψ,hψ,hout⟩ := ih ((card_le_card (subset_insert _ _)).trans hsize)
    by_cases h : a ∈ T ∪ A
    · exact ⟨ψ, by simpa [insert_eq_of_mem h] using hψ, fun x hx =>
        hout x (fun hx' => hx (mem_insert_of_mem hx'))⟩
    rw [card_insert_of_not_mem h] at hsize
    have hlt : ((T ∪ A).image ψ).card < (univ : Finset (Fin c)).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt card_image_le hsize
    obtain ⟨b,_,hnew⟩ := exists_mem_not_mem_of_card_lt_card hlt
    let ψ' := Function.update ψ a b
    have hsame (x : V) (hx : x ∈ T ∪ A) : ψ' x = ψ x :=
      Function.update_of_ne (by rintro rfl; exact h hx) _ _
    refine ⟨ψ',?_,?_⟩
    · rw [coe_insert, Set.injOn_insert (show a ∉ (↑(T ∪ A) : Set V) from h)]
      refine ⟨hψ.congr (fun x hx => (hsame x hx).symm), ?_⟩
      rintro ⟨x,hx,heq⟩
      change ψ' x = ψ' a at heq
      rw [hsame x hx, show ψ' a = b from Function.update_self _ _ _] at heq
      exact hnew (mem_image.mpr ⟨x,hx,heq⟩)
    · intro x hx
      simp only [mem_insert, not_or] at hx
      exact (Function.update_of_ne hx.1 _ _).trans (hout x hx.2)

/-- Save the original |A| colors as side information. Together with one
successful extension they determine the input coloring. -/
theorem hit_count (hc : 0 < c) (E : Finset (V → Fin c)) (T A : Finset V)
    (ht : ∀ χ ∈ E, Set.InjOn χ T)
    (hfree : ∀ χ ∈ E, ∀ ψ, (∀ x ∉ A, ψ x = χ x) → ψ ∈ E)
    (hsize : (T ∪ A).card ≤ c) :
    (E.card : ℝ) / (c : ℝ) ^ c ≤
      ((E.filter (fun χ => Set.InjOn χ (↑(T ∪ A) : Set V))).card : ℝ) := by
  let P := E.filter (fun χ => Set.InjOn χ (↑(T ∪ A) : Set V))
  have h : ∀ χ : {χ // χ ∈ E}, ∃ ψ ∈ P, ∀ x ∉ A, ψ x = χ.val x := by
    intro χ
    obtain ⟨ψ,hψ,he⟩ := extend χ T A (ht _ χ.2) hsize
    exact ⟨ψ, mem_filter.mpr ⟨hfree _ χ.2 ψ he,hψ⟩,he⟩
  let f : {χ // χ ∈ E} → ({ψ // ψ ∈ P} × (A → Fin c)) := fun χ =>
    (⟨(h χ).choose, (h χ).choose_spec.1⟩, fun x => χ.val x)
  have hf : Function.Injective f := by
    intro χ φ h'
    have h1 : (h χ).choose = (h φ).choose := congrArg (fun y => y.1.val) h'
    have h2 := congrArg Prod.snd h'
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ A
    · exact congrFun h2 ⟨x,hx⟩
    · exact ((h χ).choose_spec.2 x hx).symm.trans
        ((congrFun h1 x).trans ((h φ).choose_spec.2 x hx))
  have hcount := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe] at hcount
  have ha : A.card ≤ c := (card_le_card subset_union_right).trans hsize
  have hb : E.card ≤ P.card * c ^ c :=
    hcount.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc ha))
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast hb

variable [Fintype V]

abbrev colors (V : Type) [Fintype V] [DecidableEq V] (c : ℕ) :=
  (univ : Finset (V → Fin c))

theorem hit_output (hc : 0 < c) (A : Finset V) (ha : A.card ≤ c) :
    ((colors V c).card : ℝ) / (c : ℝ) ^ c ≤
      (((colors V c).filter (fun χ => Set.InjOn χ A)).card : ℝ) := by
  simpa using hit_count hc (colors V c) ∅ A (by simp) (by simp [colors]) (by simpa)

def miss (c : ℕ) (T : Finset V) (B : Finset (Finset V)) :=
  (colors V c).filter (fun χ =>
    Set.InjOn χ T ∧ ∀ b ∈ B, ¬Set.InjOn χ (↑(T ∪ b) : Set V))

private theorem miss_bound (hc : 0 < c) (T : Finset V) (B : Finset (Finset V))
    (hdis : (B : Set (Finset V)).Pairwise Disjoint)
    (hpetal : ∀ b ∈ B, Disjoint b T ∧ (T ∪ b).card ≤ c) :
    ((miss c T B).card : ℝ) ≤
      (colors V c).card * (1 - 1 / (c : ℝ)^c) ^ B.card := by
  induction B using Finset.induction_on with
  | empty =>
    rw [card_empty, pow_zero, mul_one]
    exact_mod_cast card_filter_le (colors V c) _
  | @insert a B ha ih =>
    rw [coe_insert, Set.pairwise_insert_of_symmetric (fun _ _ h => Disjoint.symm h)] at hdis
    obtain ⟨hta,hsize⟩ := hpetal a (mem_insert_self _ _)
    have hfree : ∀ χ ∈ miss c T B, ∀ ψ, (∀ x ∉ a, ψ x = χ x) → ψ ∈ miss c T B := by
      intro χ hχ ψ hψ
      obtain ⟨ht,hb⟩ := (mem_filter.mp hχ).2
      refine mem_filter.mpr ⟨mem_univ _, ht.congr (fun x hx =>
        (hψ x (disjoint_right.mp hta hx)).symm), ?_⟩
      intro b hbinj hinj
      have hab := hdis.2 b hbinj (by rintro rfl; exact ha hbinj)
      apply hb b hbinj
      apply hinj.congr
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact hψ x (disjoint_right.mp hta hx)
      · exact hψ x (disjoint_right.mp hab hx)
    have hcnt := hit_count hc (miss c T B) T a
      (fun χ hχ => (mem_filter.mp hχ).2.1) hfree hsize
    let P := fun (χ : V → Fin c) => Set.InjOn χ (↑(T ∪ a) : Set V)
    have he : miss c T (insert a B) = (miss c T B).filter (fun χ => ¬P χ) := by
      ext χ
      simp only [miss, mem_filter, P, forall_mem_insert]
      tauto
    have hsum : (((miss c T B).filter P).card : ℝ) +
        ((miss c T (insert a B)).card : ℝ) = (miss c T B).card := by
      rw [he]
      exact_mod_cast filter_card_add_filter_neg_card_eq_card (s := miss c T B) P
    have hr : 0 ≤ 1 - 1 / (c : ℝ)^c := by
      have hc1 : 1 ≤ (c : ℝ) := by exact_mod_cast hc
      exact sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ hc1) (by positivity))
    rw [card_insert_of_not_mem ha, pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (ih hdis.1 (fun b hb => hpetal b (mem_insert_of_mem hb))) hr)
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
    exact le_sub_comm.mpr (hcnt.trans (le_of_eq (eq_sub_of_add_eq hsum)))

/-- Bad at one retained test: injectively colored there, but not on
any of its supporting copies. -/
def bad (c : ℕ) (S : Copies V) (T : Finset V) :=
  (colors V c).filter (fun χ =>
    Set.InjOn χ T ∧ ∀ x ∈ over S T, ¬Set.InjOn χ x.1.1)

theorem bad_bound {S : Copies V} {T : Finset V}
    (hc : 0 < c) (hD : 0 < D) (hp : Packed D c S) (hfull : Full D c S T)
    (hsmall : ∀ x ∈ S, x.1.1.card ≤ c) (ε : ℝ) (he : 0 ≤ ε)
    (hdecay : ∀ m : ℕ, D ≤ m * c → (1 - 1 / (c : ℝ)^c) ^ m ≤ ε) :
    ((bad c S T).card : ℝ) ≤ (colors V c).card * ε := by
  rcases disjoint_petals hD hp hfull hsmall with ⟨x,hx,heq⟩ | ⟨B,hcnt,hdis,hb⟩
  · have hempty : bad c S T = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro χ hχ
      obtain ⟨ht,hnot⟩ := (mem_filter.mp hχ).2
      exact hnot x hx (by rwa [heq])
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  have hpetal (b) (h : b ∈ B) : ∃ x ∈ over S T, T ∪ b = x.1.1 ∧ Disjoint b T := by
    obtain ⟨x,hx,rfl⟩ := hb b h
    exact ⟨x,hx, by rw [union_comm, sdiff_union_of_subset (mem_over.mp hx).2],
      disjoint_left.mpr fun _ hy => (mem_sdiff.mp hy).2⟩
  have hsub : bad c S T ⊆ miss c T B := by
    intro χ hχ
    obtain ⟨ht,hnot⟩ := (mem_filter.mp hχ).2
    refine mem_filter.mpr ⟨mem_univ _, ht, ?_⟩
    intro b hb'
    obtain ⟨x,hx,heq,_⟩ := hpetal b hb'
    rw [heq]
    exact hnot x hx
  have hmb := miss_bound hc T B hdis (by
    intro b hb'
    obtain ⟨x,hx,heq,hd⟩ := hpetal b hb'
    exact ⟨hd, by rw [heq]; exact hsmall _ (mem_over.mp hx).1⟩)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (hmb.trans (mul_le_mul_of_nonneg_left (hdecay _ hcnt) (by positivity)))

end
end Comparison.Direct
