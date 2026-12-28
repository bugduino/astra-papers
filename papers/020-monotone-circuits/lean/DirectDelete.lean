import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-!
The deletion argument of Proposition 2.1. Sample f : V → V uniformly
and include vertex v if f v lies in a fixed W with cardinality 2k.
Counting bijections give the exact product probabilities.
-/
namespace Comparison.Direct
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def marked (W : Finset V) (f : V → V) :=
  univ.filter (fun v => f v ∈ W)

@[simp] private theorem mem_marked {W : Finset V} {f : V → V} {v : V} :
    v ∈ marked W f ↔ f v ∈ W := by simp [marked]

private def allMarked (W A : Finset V) :=
  (univ : Finset (V → V)).filter (fun f => A ⊆ marked W f)

@[simp] private theorem mem_allMarked {W A : Finset V} {f : V → V} :
    f ∈ allMarked W A ↔ ∀ v ∈ A, f v ∈ W := by
  simp [allMarked, Finset.subset_iff]

private theorem marked_insert (W A : Finset V) (a : V) (ha : a ∉ A) :
    (allMarked W (insert a A)).card * Fintype.card V = (allMarked W A).card * W.card := by
  let swap : (V → V) × V → (V → V) × V :=
    fun p => (Function.update p.1 a p.2, p.1 a)
  have hinv (p : (V → V) × V) : swap (swap p) = p := by simp [swap]
  have hchange (p : (V → V) × V) (h : p.1 ∈ allMarked W A) :
      (swap p).1 ∈ allMarked W A := by
    refine mem_allMarked.mpr ?_
    intro x hx
    have hne : x ≠ a := by rintro rfl; exact ha hx
    simpa [swap,Function.update_of_ne hne] using (mem_allMarked.mp h x hx)
  rw [← card_univ, ← card_product, ← card_product]
  apply card_bij' (fun p _ => swap p) (fun p _ => swap p) _ _
    (fun p _ => hinv p) (fun p _ => hinv p)
  · intro p hp
    have h := mem_allMarked.mp (mem_product.mp hp).1
    exact mem_product.mpr ⟨hchange p (mem_allMarked.mpr
      fun x hx => h _ (mem_insert_of_mem hx)), h _ (mem_insert_self _ _)⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    refine mem_product.mpr ⟨mem_allMarked.mpr ?_,mem_univ _⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simpa [swap] using h2
    · exact mem_allMarked.mp (hchange p h1) _ hx

private theorem marked_count (hn : 0 < Fintype.card V) (W A : Finset V) :
    ((allMarked W A).card : ℝ) =
      Fintype.card (V → V) * ((W.card : ℝ) / Fintype.card V) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [allMarked]
  | @insert a A ha ih =>
    have h : ((allMarked W (insert a A)).card : ℝ) * Fintype.card V =
        ((allMarked W A).card : ℝ) * W.card := by exact_mod_cast marked_insert W A a ha
    rw [card_insert_of_not_mem ha, pow_succ, ← mul_assoc, ← ih, ← mul_div_assoc]
    exact (eq_div_iff (by positivity)).mpr h

/-- Count a finite incidence relation first by trials and then by sets. -/
private theorem incidences {α β : Type} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ x, DecidablePred (P x)] [∀ y, DecidablePred (fun x => P x y)] :
    (∑ x ∈ s, ((t.filter (P x)).card : ℝ)) =
    ∑ y ∈ t, ((s.filter (fun x => P x y)).card : ℝ) := by
  simp only [card_filter, Nat.cast_sum]
  rw [sum_comm]

private theorem expected_card (hn : 0 < Fintype.card V) (W : Finset V) :
    (∑ f : V → V, ((marked W f).card : ℝ)) = Fintype.card (V → V) * (W.card : ℝ) := by
  unfold marked
  rw [incidences univ univ (fun (f : V → V) v => f v ∈ W)]
  have he (v : V) :
      (((univ : Finset (V → V)).filter (fun f => f v ∈ W)).card : ℝ) =
      Fintype.card (V → V) * ((W.card : ℝ) / Fintype.card V) := by
    simpa [allMarked] using marked_count hn W {v}
  simp_rw [he]
  rw [sum_const, nsmul_eq_mul, card_univ]
  rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]

private theorem expected_bad (hn : 0 < Fintype.card V) (W : Finset V)
    (F : Finset (Finset V)) :
    (∑ f : V → V, ((F.filter (fun a => a ⊆ marked W f)).card : ℝ)) =
      Fintype.card (V → V) * (∑ a ∈ F, ((W.card : ℝ) / Fintype.card V) ^ a.card) := by
  rw [incidences univ F (fun f a => a ⊆ marked W f), mul_sum]
  exact sum_congr rfl fun a _ => marked_count hn W a

omit [Fintype V] in
private theorem delete (F : Finset (Finset V)) (h : ∀ a ∈ F, a.Nonempty)
    (W : Finset V) (k : ℕ) (hcnt : (F.filter (fun a => a ⊆ W)).card + k ≤ W.card) :
    ∃ K : Finset V, K.card = k ∧ ∀ a ∈ F, ¬a ⊆ K := by
  let G := F.filter (fun a => a ⊆ W)
  let pick : {a // a ∈ G} → V := fun a => (h _ (mem_filter.mp a.2).1).choose
  let U := G.attach.image pick
  have hc : U.card ≤ G.card := card_image_le.trans_eq card_attach
  have hcnt' : G.card + k ≤ W.card := hcnt
  have hleft : k ≤ (W \ U).card := by
    have := card_le_card_sdiff_add_card (s := W) (t := U)
    omega
  obtain ⟨K,hsub,hk⟩ := exists_subset_card_eq hleft
  refine ⟨K,hk,?_⟩
  intro a ha hak
  have hag : a ∈ G := mem_filter.mpr ⟨ha,hak.trans (hsub.trans sdiff_subset)⟩
  let x : {a // a ∈ G} := ⟨a,hag⟩
  have hx : pick x ∈ a := (h _ (mem_filter.mp x.2).1).choose_spec
  exact (mem_sdiff.mp (hsub (hak hx))).2 (mem_image_of_mem pick (mem_attach _ x))

/-- The expected number left after deleting one vertex per fully sampled
obstruction is greater than k. A k-subset of such an outcome works. -/
theorem avoids_weighted {k c : ℕ} (hk : 0 < k) (hkn : 2 * k ≤ Fintype.card V)
    (F : Finset (Finset V)) (hlarge : ∀ a ∈ F, c < a.card)
    (hcost : (∑ a ∈ F, (2 * (k : ℝ) / Fintype.card V) ^ a.card) < k) :
    ∃ K : Finset V, K.card = k ∧ ∀ a ∈ F, ¬a ⊆ K := by
  have hn : 0 < Fintype.card V := by omega
  obtain ⟨W, _, hw⟩ := exists_subset_card_eq
    (show 2 * k ≤ (univ : Finset V).card by simpa)
  have he := expected_card hn W
  have hbad := expected_bad hn W F
  rw [hw, Nat.cast_mul, Nat.cast_ofNat] at he hbad
  have hex : ∃ f : V → V,
      (F.filter (fun a => a ⊆ marked W f)).card + k ≤ (marked W f).card := by
    by_contra! h
    have hsum : (∑ f : V → V, ((marked W f).card : ℝ)) ≤
        ∑ f : V → V, (((F.filter (fun a => a ⊆ marked W f)).card : ℝ) + k) :=
      sum_le_sum fun f _ => by exact_mod_cast (h f).le
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, he] at hsum
    letI : Nonempty (V → V) := ⟨id⟩
    have hpos : (0 : ℝ) < Fintype.card (V → V) := by
      exact_mod_cast (Fintype.card_pos (α := V → V))
    have hlt := mul_lt_mul_of_pos_left hcost hpos
    linarith
  obtain ⟨f,hf⟩ := hex
  exact delete F (fun a ha => card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hlarge a ha)))
    (marked W f) k hf

theorem avoids {k c : ℕ} (hk : 0 < k) (hkn : 2 * k ≤ Fintype.card V)
    (F : Finset (Finset V)) (hlarge : ∀ a ∈ F, c < a.card)
    (hcost : (F.card : ℝ) * (2 * (k : ℝ) / Fintype.card V) ^ (c + 1) < k) :
    ∃ K : Finset V, K.card = k ∧ ∀ a ∈ F, ¬a ⊆ K := by
  apply avoids_weighted hk hkn F hlarge
  have hn : 0 < Fintype.card V := by omega
  have hr : 2 * (k : ℝ) / Fintype.card V ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hkn)
  refine lt_of_le_of_lt ?_ hcost
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun a ha => pow_le_pow_of_le_one (by positivity) hr (hlarge a ha)

end
end Comparison.Direct
