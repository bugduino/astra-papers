import DirectDAG
import Mathlib.Algebra.BigOperators.Field

/-! Counting surviving tests simultaneously by cardinality and overlap.
Double-count the copies above each retained set against an arbitrary
nonnegative weight. Binomial coefficients and the generating function
used for the sharpened bound are two special cases. -/
namespace Comparison.Direct
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {D c s : ℕ}

private theorem subfamily (X : Finset (Finset V)) (I U : Finset V)
    (h : ∀ A ∈ X, I ⊆ A ∧ A ⊆ U) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ A ∈ X, w (A \ I).card) ≤ ∑ A ∈ (U \ I).powerset, w A.card := by
  let f := fun A : Finset V => A \ I
  have he : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y := by
    intro x hx y hy he
    change x \ I = y \ I at he
    exact (sdiff_union_of_subset (h x hx).1).symm.trans
      ((congrArg (fun z => z ∪ I) he).trans (sdiff_union_of_subset (h y hy).1))
  have hs : X.image f ⊆ (U \ I).powerset := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact mem_powerset.mpr (sdiff_subset_sdiff (h B hb).2 (Subset.refl _))
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun A : Finset V => w A.card)
    hs (fun _ _ _ => hw _)
  rw [sum_image he] at hh
  exact hh

private theorem double_count (X : Finset (Finset V)) (I : Finset V)
    (S : Copies V) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hI : ∀ A ∈ X, I ⊆ A) (hs : ∀ x ∈ S, x.1.1.card ≤ c)
    (hpacked : Packed D c S) (hfull : ∀ A ∈ X, Full D c S A)
    (K : ℝ) (hk : 0 ≤ K)
    (hk' : ∀ U : Finset V, U.card ≤ c - I.card → (∑ A ∈ U.powerset, w A.card) ≤ K) :
    (∑ A ∈ X, (D : ℝ) ^ (c - A.card) * w (A \ I).card) ≤
      (D : ℝ) ^ (c - I.card) * K := by
  have he (A) (ha : A ∈ X) :
      (D : ℝ) ^ (c - A.card) * w (A \ I).card =
      ∑ x ∈ over S I, if A ⊆ x.1.1 then w (A \ I).card else 0 := by
    have hf : (over S I).filter (fun x => A ⊆ x.1.1) = over S A := by
      ext x
      simp only [mem_filter,mem_over]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,(hI _ ha).trans h.2⟩,h.2⟩⟩
    rw [← sum_filter, hf, sum_const, nsmul_eq_mul, show (over S A).card = _ from hfull A ha,
      Nat.cast_pow]
  rw [sum_congr rfl he, sum_comm]
  calc
    _ ≤ ∑ _ ∈ over S I, K := by
      refine sum_le_sum ?_
      intro x hx
      rw [← sum_filter]
      refine (subfamily _ I x.1.1 (fun _ ha => ⟨hI _ (mem_filter.mp ha).1,
        (mem_filter.mp ha).2⟩) w hw).trans (hk' _ ?_)
      rw [card_sdiff (mem_over.mp hx).2]
      exact Nat.sub_le_sub_right (hs x (mem_over.mp hx).1) _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hpacked I)) hk

def sets (C : Circuit (V × V) s) (hD : 0 < D) (c : ℕ) (u : Wire (V × V) s) :=
  (tests C hD c u).image Prod.fst

variable (C : Circuit (V × V) s) (hD : 0 < D)

theorem weighted_profile (hc : 2 ≤ c) (u : Wire (V × V) s) (I : Finset V)
    (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (K : ℝ) (hk : 0 ≤ K)
    (hk' : ∀ U : Finset V, U.card ≤ c - I.card → (∑ A ∈ U.powerset, w A.card) ≤ K) :
    (∑ A ∈ (sets C hD c u).filter (fun A => I ⊆ A),
      w (A \ I).card / (D : ℝ) ^ (A \ I).card) ≤ K := by
  let X := (sets C hD c u).filter (fun A => I ⊆ A)
  have hI : ∀ A ∈ X, I ⊆ A := fun _ ha => (mem_filter.mp ha).2
  have hsmall : ∀ A ∈ X, A.card ≤ c := by
    intro A ha
    obtain ⟨a,ha',rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact tests_small C hD hc _ a ha'
  have hbase (U : Finset V) (hu : U.card ≤ c) (hb : ∀ a ∈ tests C hD c u, a.1 ⊆ U) :
      (∑ A ∈ X, w (A \ I).card / (D : ℝ) ^ (A \ I).card) ≤ K := by
    rcases X.eq_empty_or_nonempty with hem | ⟨A,ha⟩
    · simpa [hem] using hk
    have hsub (B) (hb' : B ∈ X) : I ⊆ B ∧ B ⊆ U := by
      obtain ⟨a,ha',rfl⟩ := mem_image.mp (mem_filter.mp hb').1
      exact ⟨hI _ hb',hb a ha'⟩
    have hiu := (hI _ ha).trans (hsub _ ha).2
    refine le_trans ?_ ((subfamily X I U hsub w hw).trans (hk' _ ?_))
    · exact sum_le_sum fun _ _ => div_le_self (hw _) (one_le_pow₀ (by exact_mod_cast hD))
    · rw [card_sdiff hiu]
      exact Nat.sub_le_sub_right hu _
  cases u with
  | input e =>
    apply hbase {e.1,e.2} ((card_insert_le _ _).trans (by simpa))
    rw [tests,source]
    split <;> simp
  | const r =>
    apply hbase ∅ (Nat.zero_le _)
    simp [tests]
  | gate i =>
    let R := atGate C hD c i
    have hf (A) (ha : A ∈ X) : Full D c R.S A := by
      obtain ⟨a,ha',rfl⟩ := mem_image.mp (mem_filter.mp ha).1
      rw [tests_gate] at ha'
      exact (R.supports a ha').1
    have hsum := double_count X I R.S w hw hI
      (fun x hx => (mem_filter.mp (R.fromF x hx)).2) R.pack hf K hk hk'
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (D : ℝ) ^ (c-I.card) by positivity)
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) hsum
    intro A ha
    have he : c - I.card = c - A.card + (A \ I).card := by
      rw [card_sdiff (hI A ha)]
      have := hsmall A ha
      have := card_le_card (hI A ha)
      omega
    rw [he,pow_add,mul_assoc,mul_div_cancel₀ _ (by positivity)]

/-- The coefficient bound of the paper. Here j = i - |I|. -/
theorem profile (hc : 2 ≤ c) (u : Wire (V × V) s) (I : Finset V) (j : ℕ) :
    ((sets C hD c u).filter (fun A => I ⊆ A ∧ (A \ I).card = j)).card ≤
      (c-I.card).choose j * D ^ j := by
  let w := fun i : ℕ => if i = j then (D : ℝ)^j else 0
  have hw (i) : 0 ≤ w i := by unfold w; split <;> positivity
  let K := ((c-I.card).choose j : ℝ) * D ^ j
  have hk (U : Finset V) (hu : U.card ≤ c - I.card) :
      (∑ A ∈ U.powerset, w A.card) ≤ K := by
    unfold w K
    have he : U.powerset.filter (fun A => A.card = j) = U.powersetCard j := by
      ext A
      simp
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, card_powersetCard]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ hu))
      (by positivity)
  have hp := weighted_profile C hD hc u I w hw K (by unfold K; positivity) hk
  have he (A : Finset V) : w (A \ I).card / (D : ℝ) ^ (A \ I).card =
      if (A \ I).card = j then (1 : ℝ) else 0 := by
    unfold w
    split
    · next hj => rw [hj, div_self (by positivity)]
    · rw [zero_div]
  simp_rw [he] at hp
  rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one] at hp
  exact_mod_cast (show _ ≤ ((c-I.card).choose j : ℝ) * D ^ j from hp)

theorem gen_profile (hc : 2 ≤ c) (u : Wire (V × V) s) (I : Finset V) (r : ℝ)
    (hr : 0 ≤ r) :
    (∑ A ∈ (sets C hD c u).filter (fun A => I ⊆ A),
      r ^ (A \ I).card / (D : ℝ) ^ (A \ I).card) ≤ (1+r) ^ (c-I.card) := by
  apply weighted_profile C hD hc u I (fun i => r^i) (by intro; positivity) _
    (by positivity)
  intro U hu
  have h := prod_one_add (f := fun _ : V => r) U
  simp only [prod_const] at h
  rw [← h]
  exact pow_le_pow_right₀ (by linarith) hu

private theorem fixed_first (hc : 2 ≤ c) (u : Wire (V × V) s) (A : Finset V)
    (ha : A.card ≤ c) :
    (∑ B ∈ sets C hD c u, 1 / (D : ℝ) ^ (A ∪ B).card) ≤
      (2 : ℝ)^c * ((3/2 : ℝ)^A.card / (D : ℝ)^A.card) := by
  let w := fun (I B : Finset V) => if I ⊆ B then 1 / (D : ℝ) ^ (B \ I).card else 0
  have hw (I B) : 0 ≤ w I B := by unfold w; split <;> positivity
  have hb (B : Finset V) : 1 / (D : ℝ) ^ (A ∪ B).card ≤
      (∑ I ∈ A.powerset, w I B) / (D : ℝ)^A.card := by
    have hs := single_le_sum (f := fun I => w I B)
      (fun I _ => hw I B) (mem_powerset.mpr (show A ∩ B ⊆ A from inter_subset_left))
    refine le_trans ?_ (div_le_div_of_nonneg_right hs (by positivity))
    simp only [w, if_pos inter_subset_right, sdiff_inter_self_right, div_div,
      ← pow_add, card_sdiff_add_card, union_comm, le_refl]
  have hi (I : Finset V) (hI : I ∈ A.powerset) :
      (∑ B ∈ sets C hD c u, w I B) ≤ (2 : ℝ)^c * (1 / 2 : ℝ)^I.card := by
    have h := gen_profile C hD hc u I 1 (by norm_num)
    simp only [one_pow,one_add_one_eq_two] at h
    unfold w
    rw [← sum_filter]
    refine le_trans h (le_of_eq ?_)
    rw [div_pow,one_pow,← mul_div_assoc,mul_one, eq_div_iff (by positivity),← pow_add,
      Nat.sub_add_cancel ((card_le_card (mem_powerset.mp hI)).trans ha)]
  refine le_trans (sum_le_sum (fun B _ => hb B)) ?_
  rw [← sum_div, sum_comm]
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum hi) (by positivity)) ?_
  rw [← mul_sum, ← mul_div_assoc]
  have h := prod_one_add (f := fun _ : V => (1/2 : ℝ)) A
  simp only [prod_const] at h
  rw [← h, show (1 : ℝ) + 1/2 = 3/2 by norm_num]

theorem pair_weight (hc : 2 ≤ c) (u v : Wire (V × V) s) :
    (∑ p ∈ sets C hD c u ×ˢ sets C hD c v, 1 / (D : ℝ) ^ (p.1 ∪ p.2).card) ≤
      (5 : ℝ)^c := by
  rw [sum_product]
  have h := gen_profile C hD hc u ∅ (3/2) (by norm_num)
  simp at h
  refine le_trans (sum_le_sum (fun A ha => fixed_first C hD hc v A ?_)) ?_
  · obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
    exact tests_small C hD hc u a ha'
  · rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    rw [← mul_pow, show (2 : ℝ) * (1 + 3 / 2) = 5 by norm_num]


end
end Comparison.Direct
