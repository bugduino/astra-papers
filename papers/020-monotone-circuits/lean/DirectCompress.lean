import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The greedy compression in Proposition 2.1. Real scores need not be distinct.
An extra natural-number tag distinguishes copies of a scored test.
-/
namespace Comparison.Direct
open Finset
open scoped Classical
noncomputable section

abbrev Test (V : Type) := Finset V × ℝ
abbrev Family (V : Type) := Finset (Test V)
abbrev Copies (V : Type) := Finset (Test V × ℕ)

variable {V : Type} [DecidableEq V] {D c : ℕ}

def over (S : Copies V) (T : Finset V) : Copies V :=
  S.filter (fun x => T ⊆ x.1.1)

@[simp] theorem mem_over {S : Copies V} {T : Finset V} {x : Test V × ℕ} :
    x ∈ over S T ↔ x ∈ S ∧ T ⊆ x.1.1 := mem_filter

@[simp] theorem over_empty (S : Copies V) : over S ∅ = S := by
  ext x
  simp

def Packed (D c : ℕ) (S : Copies V) :=
  ∀ T : Finset V, (over S T).card ≤ D ^ (c - T.card)

def Full (D c : ℕ) (S : Copies V) (T : Finset V) :=
  (over S T).card = D ^ (c - T.card)

def Covered (D c : ℕ) (S : Copies V) (a : Test V) :=
  ∃ T ⊆ a.1, Full D c S T ∧ ∀ x ∈ over S T, a.2 ≤ x.1.2

private theorem fill (a : Test V) (n : ℕ) (S : Copies V)
    (hpack : Packed D c S) (hn : D ^ c ≤ S.card + n) :
    ∃ U : Copies V, Packed D c U ∧
      (∀ x ∈ U, x ∈ S ∨ x.1 = a) ∧
      (∀ b : Test V, Covered D c S b → Covered D c U b) ∧
      ∃ T ⊆ a.1, Full D c U T := by
  induction n generalizing S with
  | zero =>
    have h := hpack ∅
    simp only [over_empty, card_empty, Nat.sub_zero] at h
    exact ⟨S, hpack, fun _ hx => .inl hx, fun _ hb => hb,
      ∅, empty_subset _, by simp [Full, show S.card = D ^ c by omega]⟩
  | succ n ih =>
    by_cases h : ∃ T ⊆ a.1, Full D c S T
    · exact ⟨S, hpack, fun _ hx => .inl hx, fun _ hb => hb, h⟩
    push_neg at h
    obtain ⟨r, hr⟩ := (S.image Prod.snd).exists_nat_subset_range
    let x := (a, r)
    have hx : x ∉ S := fun hs =>
      (lt_irrefl r) (mem_range.mp (hr (mem_image_of_mem Prod.snd hs)))
    let R := insert x S
    have unchanged (T : Finset V) (hT : Full D c S T) : over R T = over S T := by
      have hnT : ¬T ⊆ a.1 := fun ht => h T ht hT
      simp [R, x, over, filter_insert, hnT]
    have hrpack : Packed D c R := by
      intro T
      have ht := hpack T
      by_cases hT : T ⊆ a.1
      · have ht' : (over S T).card ≠ D ^ (c - T.card) := h T hT
        have hn' : x ∉ over S T := fun hu => hx (mem_over.mp hu).1
        rw [show over R T = insert x (over S T) by simp [R, x, over, filter_insert, hT],
          card_insert_of_not_mem hn']
        omega
      · rw [show over R T = over S T by simp [R, x, over, filter_insert, hT]]
        exact ht
    have hcount : D ^ c ≤ R.card + n := by
      rw [show R = insert x S from rfl, card_insert_of_not_mem hx]
      omega
    obtain ⟨U, hU, hmem, hcov, hfull⟩ := ih R hrpack hcount
    refine ⟨U, hU, ?_, ?_, hfull⟩
    · intro y hy
      rcases hmem y hy with h' | h'
      · rcases mem_insert.mp h' with rfl | hs
        · exact .inr rfl
        · exact .inl hs
      · exact .inr h'
    · rintro b ⟨T, ht, ht', hb⟩
      apply hcov
      exact ⟨T, ht, by unfold Full; rw [unchanged T ht']; exact ht',
        by rw [unchanged T ht']; exact hb⟩

/-- Process the highest scores first. The proof removes one minimum and
then fills it after the recursive processing of the other tests. -/
theorem pack (D c : ℕ) (F : Family V) :
    ∃ S : Copies V, Packed D c S ∧ (∀ x ∈ S, x.1 ∈ F) ∧
      (∀ a ∈ F, Covered D c S a) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp [Packed, over], by simp, by simp⟩
    obtain ⟨a, ha, hmin⟩ := F.exists_min_image Prod.snd hne
    obtain ⟨S, hp, hs, hc⟩ := ih _ (erase_ssubset ha)
    obtain ⟨U, hu, hmem, hcov, T, ht, hfull⟩ :=
      fill a (D ^ c) S hp (Nat.le_add_left _ _)
    have hall : ∀ x ∈ U, x.1 ∈ F := by
      intro x hx
      rcases hmem x hx with hx' | hx'
      · exact (mem_erase.mp (hs x hx')).2
      · rwa [hx']
    refine ⟨U, hu, hall, ?_⟩
    intro b hb
    by_cases h : b = a
    · subst b
      exact ⟨T, ht, hfull, fun x hx => hmin _ (hall x (mem_over.mp hx).1)⟩
    · exact hcov _ (hc _ (mem_erase.mpr ⟨h,hb⟩))

/-- All information needed from one compression, including that each
retained test is supported by sufficiently high-scoring original copies. -/
structure Compression (D c : ℕ) (F : Family V) where
  S : Copies V
  out : Family V
  pack : Packed D c S
  fromF : ∀ x ∈ S, x.1 ∈ F
  bound : out.card ≤ (2 * D) ^ c
  dominates : ∀ a ∈ F, ∃ t ∈ out, t.1 ⊆ a.1 ∧ a.2 ≤ t.2
  supports : ∀ t ∈ out, Full D c S t.1 ∧ ∀ x ∈ over S t.1, t.2 ≤ x.1.2

theorem over_nonempty {S : Copies V} {T : Finset V}
    (hD : 0 < D) (h : Full D c S T) : (over S T).Nonempty :=
  card_pos.mp (h.symm ▸ Nat.pow_pos hD)

def compress (D c : ℕ) (F : Family V) (hD : 0 < D)
    (hsmall : ∀ a ∈ F, a.1.card ≤ c) : Compression D c F := by
  let S := (pack D c F).choose
  have hp : Packed D c S := (pack D c F).choose_spec.1
  have hf : ∀ x ∈ S, x.1 ∈ F := (pack D c F).choose_spec.2.1
  have hc : ∀ a ∈ F, Covered D c S a := (pack D c F).choose_spec.2.2
  let P := S.biUnion (fun x => x.1.1.powerset)
  let A := P.filter (Full D c S)
  have ha (T : Finset V) : T ∈ A ↔ Full D c S T := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨x, hx⟩ := over_nonempty hD h
    exact mem_biUnion.mpr ⟨x, (mem_over.mp hx).1, mem_powerset.mpr (mem_over.mp hx).2⟩
  let score : {T // T ∈ A} → Test V := fun t =>
    (t.1, (over S t.1).inf' (over_nonempty hD ((ha _).mp t.2)) (fun x => x.1.2))
  refine ⟨S, A.attach.image score, hp, hf, ?_, ?_, ?_⟩
  · have hs : S.card ≤ D ^ c := by simpa using hp ∅
    calc
      _ ≤ A.attach.card := card_image_le
      _ = A.card := card_attach
      _ ≤ P.card := card_filter_le _ _
      _ ≤ S.card * 2 ^ c := card_biUnion_le_card_mul _ _ _ (by
        intro x hx
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (hsmall _ (hf x hx)))
      _ ≤ D ^ c * 2 ^ c := Nat.mul_le_mul_right _ hs
      _ = (2 * D) ^ c := by rw [mul_pow, mul_comm]
  · intro a ha'
    obtain ⟨T, ht, hfull, hm⟩ := hc a ha'
    let t : {T // T ∈ A} := ⟨T, (ha _).mpr hfull⟩
    exact ⟨score t, mem_image_of_mem _ (mem_attach _ _), ht, le_inf' (over_nonempty hD hfull) _ hm⟩
  · intro t ht
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht
    exact ⟨(ha _).mp u.2, fun x hx => inf'_le _ hx⟩

theorem Compression.small {F : Family V} (R : Compression D c F)
    (hD : 0 < D) (hsmall : ∀ a ∈ F, a.1.card ≤ c) :
    ∀ t ∈ R.out, t.1.card ≤ c := by
  intro t ht
  obtain ⟨x, hx⟩ := over_nonempty hD (R.supports t ht).1
  obtain ⟨hs, hsub⟩ := mem_over.mp hx
  exact (card_le_card hsub).trans (hsmall _ (R.fromF x hs))

private theorem packing (A : Finset (Finset V)) (hn : ∀ a ∈ A, a.Nonempty) :
    ∃ B ⊆ A, (B : Set (Finset V)).Pairwise Disjoint ∧
      ∀ a ∈ A, ∃ b ∈ B, ¬Disjoint a b := by
  let G := A.powerset.filter (fun B : Finset (Finset V) => (B : Set (Finset V)).Pairwise Disjoint)
  have he : ∅ ∈ G := by simp [G]
  obtain ⟨B,hB,hmax⟩ := G.exists_max_image card ⟨_,he⟩
  obtain ⟨hsub,hdis⟩ := mem_filter.mp hB
  refine ⟨B, mem_powerset.mp hsub, hdis, ?_⟩
  intro a ha
  by_contra! h
  have hnB : a ∉ B := by
    intro h'
    obtain ⟨x, hx⟩ := hn a ha
    exact disjoint_left.mp (h a h') hx hx
  have hi : insert a B ∈ G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha (mem_powerset.mp hsub)), ?_⟩
    rw [coe_insert, Set.pairwise_insert_of_symmetric (fun _ _ h => Disjoint.symm h)]
    exact ⟨hdis, fun b hb _ => h b hb⟩
  have hlt := hmax _ hi
  rw [card_insert_of_not_mem hnB] at hlt
  omega

/-- A retained set is itself a copy or has at least D/c disjoint petals.
Even though the original supports may coincide, the capacities count copies. -/
theorem disjoint_petals {S : Copies V} {T : Finset V}
    (hD : 0 < D) (hp : Packed D c S) (hfull : Full D c S T)
    (hsmall : ∀ x ∈ S, x.1.1.card ≤ c) :
    (∃ x ∈ over S T, x.1.1 = T) ∨
    ∃ B : Finset (Finset V), D ≤ B.card * c ∧
      (B : Set (Finset V)).Pairwise Disjoint ∧
      ∀ b ∈ B, ∃ x ∈ over S T, b = x.1.1 \ T := by
  by_cases h : ∃ x ∈ over S T, x.1.1 = T
  · exact .inl h
  right
  push_neg at h
  let A := (over S T).image (fun x => x.1.1 \ T)
  have ha (a : Finset V) (ha : a ∈ A) : ∃ x ∈ over S T, a = x.1.1 \ T := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact ⟨x,hx,rfl⟩
  have hn (a : Finset V) (ha' : a ∈ A) : a.Nonempty := by
    obtain ⟨x,hx,rfl⟩ := ha _ ha'
    exact sdiff_nonempty.mpr (fun hsub => h x hx (Subset.antisymm hsub (mem_over.mp hx).2))
  obtain ⟨B,hsub,hdis,hmax⟩ := packing A hn
  refine ⟨B, ?_, hdis, fun b hb => ha _ (hsub hb)⟩
  let U := B.biUnion id
  have hsize : U.card ≤ B.card * c := by
    apply card_biUnion_le_card_mul
    intro b hb
    obtain ⟨x,hx,rfl⟩ := ha _ (hsub hb)
    exact (card_le_card sdiff_subset).trans (hsmall x (mem_over.mp hx).1)
  have hhit : over S T ⊆ U.biUnion (fun v => over S (insert v T)) := by
    intro x hx
    obtain ⟨b,hb,hb'⟩ := hmax _ (mem_image_of_mem _ hx)
    obtain ⟨v,hv,hv'⟩ := not_disjoint_iff.mp hb'
    obtain ⟨hs,hsub'⟩ := mem_over.mp hx
    exact mem_biUnion.mpr ⟨v, mem_biUnion.mpr ⟨b,hb,hv'⟩,
      mem_over.mpr ⟨hs,insert_subset (mem_sdiff.mp hv).1 hsub'⟩⟩
  have hub : (U.biUnion (fun v => over S (insert v T))).card ≤
      U.card * D ^ (c - (T.card + 1)) := by
    apply card_biUnion_le_card_mul
    intro v hv
    obtain ⟨b,hb,hv'⟩ := mem_biUnion.mp hv
    obtain ⟨x,hx,rfl⟩ := ha _ (hsub hb)
    have hvt : v ∉ T := (mem_sdiff.mp hv').2
    simpa [card_insert_of_not_mem hvt] using hp (insert v T)
  obtain ⟨x,hx⟩ := over_nonempty hD hfull
  have htc : T.card < c := (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨(mem_over.mp hx).2, (h x hx).symm⟩)).trans_le (hsmall x (mem_over.mp hx).1)
  refine le_trans ?_ hsize
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hD : 0 < D ^ (c - (T.card + 1)))
  calc
    _ = D ^ (c - T.card) := by
      conv => rhs; rw [show c - T.card = (c - (T.card + 1)) + 1 by omega, pow_succ, mul_comm]
    _ = (over S T).card := hfull.symm
    _ ≤ _ := (card_le_card hhit).trans hub

end
end Comparison.Direct
