import Circuit
import DirectGraphs
import DirectColors

/-!
One deterministic scored family for each wire, and one contribution to
each exceptional family per operation in the DAG. The positive induction
needs only one scoring witness per wire. The negative induction bounds
every injectively colored witness simultaneously.
-/
namespace Comparison.Direct
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {D c s : ℕ}

def join (f : ℝ → ℝ → ℝ) (p : Test V × Test V) : Test V :=
  (p.1.1 ∪ p.2.1, f p.1.2 p.2.2)

def keep (c : ℕ) (f : ℝ → ℝ → ℝ) (X Y : Family V) : Family V :=
  ((X ×ˢ Y).image (join f)).filter (fun a => a.1.card ≤ c)

def merge (hD : 0 < D) (c : ℕ) (f : ℝ → ℝ → ℝ) (X Y : Family V) :
    Compression D c (keep c f X Y) :=
  compress D c _ hD (fun _ ha => (mem_filter.mp ha).2)

/-- The input indexed by a diagonal pair is always zero. -/
def source (e : V × V) : Family V :=
  if e.1 = e.2 then {(∅,0)} else {(∅,0),({e.1,e.2},1)}

variable (C : Circuit (V × V) s) (hD : 0 < D)

def tests (c : ℕ) : Wire (V × V) s → Family V
  | .input e => source e
  | .const r => {(∅, r)}
  | .gate i =>
    (merge hD c (C.op i) (tests c (C.left i)) (tests c (C.right i))).out
termination_by w => w.depthIndex
decreasing_by
  · exact Wire.depth_lt (C.ltL i)
  · exact Wire.depth_lt (C.ltR i)

def pairs (c : ℕ) (i : Fin s) :=
  tests C hD c (C.left i) ×ˢ tests C hD c (C.right i)

def atGate (c : ℕ) (i : Fin s) :=
  merge hD c (C.op i) (tests C hD c (C.left i)) (tests C hD c (C.right i))

theorem tests_gate (i : Fin s) :
    tests C hD c (.gate i) = (atGate C hD c i).out := by rw [tests]; rfl

theorem tests_small (hc : 2 ≤ c) (w : Wire (V × V) s) :
    ∀ a ∈ tests C hD c w, a.1.card ≤ c := by
  cases w with
  | input e =>
    rw [tests,source]
    split
    · simp
    · simp only [mem_insert, mem_singleton]
      rintro a (rfl | rfl)
      · exact Nat.zero_le _
      · exact (card_insert_le _ _).trans (by simpa)
  | const r => simp [tests]
  | gate i =>
    rw [tests_gate]
    exact (atGate C hD c i).small hD (fun _ ha => (mem_filter.mp ha).2)

theorem tests_bound (hc : 2 ≤ c) (w : Wire (V × V) s) :
    (tests C hD c w).card ≤ (2 * D)^c := by
  have hb : 2 ≤ (2 * D)^c := calc
    2 ≤ 2 * D := by omega
    _ = (2 * D)^1 := by rw [pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  cases w with
  | input e =>
    rw [tests,source]
    split
    · rw [card_singleton]; omega
    · exact (card_insert_le _ _).trans (by simpa)
  | const r => rw [tests,card_singleton]; omega
  | gate i => rw [tests_gate]; exact (atGate C hD c i).bound

/-- All oversized unions, including any from a gate with multiple parents
only once. -/
def forbidden (c : ℕ) : Finset (Finset V) :=
  univ.biUnion (fun i : Fin s =>
    ((pairs C hD c i).image (fun p => p.1.1 ∪ p.2.1)).filter (fun a => c < a.card))

theorem forbidden_large (c : ℕ) : ∀ a ∈ forbidden C hD c, c < a.card := by
  intro a ha
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
  exact (mem_filter.mp hi).2

theorem forbidden_bound (hc : 2 ≤ c) :
    (forbidden C hD c).card ≤ s * ((2 * D)^c)^2 := by
  conv => rhs; rw [← Fintype.card_fin s, ← card_univ]
  apply card_biUnion_le_card_mul
  intro i _
  refine (card_filter_le _ _).trans (card_image_le.trans ?_)
  rw [pairs,card_product,sq]
  exact Nat.mul_le_mul (tests_bound C hD hc _) (tests_bound C hD hc _)

theorem positive_reading (K : Finset V) (haf : ∀ a ∈ forbidden C hD c, ¬a ⊆ K)
    (w : Wire (V × V) s) :
    ∃ a ∈ tests C hD c w, a.1 ⊆ K ∧ C.val (clique K) w ≤ a.2 := by
  cases w with
  | input e =>
    rw [tests,source,Circuit.val_input]
    by_cases h : clique K e = true
    · obtain ⟨hne,hx,hy⟩ := (clique_iff _ _).mp h
      rw [if_neg hne,if_pos h]
      exact ⟨({e.1,e.2},1), by simp, insert_subset hx (singleton_subset_iff.mpr hy),le_rfl⟩
    · rw [if_neg h]
      exact ⟨(∅,0), by split <;> simp, empty_subset _,le_rfl⟩
  | const r => exact ⟨(∅,r), by simp [tests], empty_subset _, by simp⟩
  | gate i =>
    obtain ⟨x,hx,hsubx,hvx⟩ := positive_reading K haf (C.left i)
    obtain ⟨y,hy,hsuby,hvy⟩ := positive_reading K haf (C.right i)
    have hsub : x.1 ∪ y.1 ⊆ K := union_subset hsubx hsuby
    have hp : (x,y) ∈ pairs C hD c i := mem_product.mpr ⟨hx,hy⟩
    have hsize : (x.1 ∪ y.1).card ≤ c := by
      apply le_of_not_gt
      intro hlu
      exact haf _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
        ⟨mem_image_of_mem (fun p => p.1.1 ∪ p.2.1) hp,hlu⟩⟩) hsub
    obtain ⟨t,ht,htsub,hvt⟩ := (atGate C hD c i).dominates (join (C.op i) (x,y))
      (mem_filter.mpr ⟨mem_image_of_mem _ hp,hsize⟩)
    rw [tests_gate,Circuit.val_gate]
    exact ⟨t,ht,htsub.trans hsub,(C.mono i hvx hvy).trans hvt⟩
termination_by w.depthIndex
decreasing_by
  · exact Wire.depth_lt (C.ltL i)
  · exact Wire.depth_lt (C.ltR i)

variable [Fintype V]

def exceptions (c : ℕ) :=
  univ.biUnion (fun i : Fin s =>
    (atGate C hD c i).out.biUnion (fun t => bad c (atGate C hD c i).S t.1))

theorem negative_reading (χ : V → Fin c) (hgood : χ ∉ exceptions C hD c)
    (w : Wire (V × V) s) :
    ∀ a ∈ tests C hD c w, Set.InjOn χ a.1 → a.2 ≤ C.val (color χ) w := by
  cases w with
  | input e =>
    rw [tests,source,Circuit.val_input]
    have hz : (0 : ℝ) ≤ if color χ e then 1 else 0 := by split <;> simp
    split
    · intro a ha _
      rw [mem_singleton.mp ha]
      exact hz
    · next hne =>
      intro a ha hi
      rcases mem_insert.mp ha with rfl | ha
      · exact hz
      · have heq := mem_singleton.mp ha
        subst a
        have h : color χ e = true := (color_iff _ _).mpr (fun he =>
          hne (hi (by simp) (by simp) he))
        rw [if_pos h]
  | const r =>
    rw [tests,Circuit.val_const]
    intro a ha _
    rw [mem_singleton.mp ha]
  | gate i =>
    rw [tests_gate,Circuit.val_gate]
    intro t ht hi
    let R := atGate C hD c i
    have hex : ∃ x ∈ over R.S t.1, Set.InjOn χ x.1.1 := by
      by_contra! h
      exact hgood (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨t,ht,
        mem_filter.mpr ⟨mem_univ _,hi,h⟩⟩⟩)
    obtain ⟨x,hx,hix⟩ := hex
    have hvt := (R.supports t ht).2 x hx
    have hkeep := R.fromF x (mem_over.mp hx).1
    obtain ⟨⟨a,b⟩,hp,heq⟩ := mem_image.mp (mem_filter.mp hkeep).1
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    rw [← heq] at hvt hix
    exact hvt.trans (C.mono i
      (negative_reading χ hgood (C.left i) a ha (hix.mono (by simp [join])))
      (negative_reading χ hgood (C.right i) b hb (hix.mono (by simp [join]))))
termination_by w.depthIndex
decreasing_by
  · exact Wire.depth_lt (C.ltL i)
  · exact Wire.depth_lt (C.ltR i)

private theorem union_bound {α β : Type} [DecidableEq β] (A : Finset α)
    (F : α → Finset β) (r : ℝ) (h : ∀ a ∈ A, ((F a).card : ℝ) ≤ r) :
    ((A.biUnion F).card : ℝ) ≤ A.card * r := by
  calc
    _ ≤ ((∑ a ∈ A, (F a).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _ ∈ A, r := by rw [Nat.cast_sum]; exact sum_le_sum h
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem exceptions_bound (hc : 0 < c) (ε : ℝ) (he : 0 ≤ ε)
    (hdecay : ∀ m : ℕ, D ≤ m * c → (1 - 1 / (c : ℝ)^c) ^ m ≤ ε) :
    ((exceptions C hD c).card : ℝ) ≤
      (colors V c).card * ((s : ℝ) * ((2 * D)^c : ℕ) * ε) := by
  let r := ((colors V c).card : ℝ) * ε
  have hr : 0 ≤ r := by unfold r; positivity
  calc
    _ ≤ ((univ : Finset (Fin s)).card : ℝ) * (((2 * D)^c : ℕ) * r) := by
      apply union_bound
      intro i _
      let R := atGate C hD c i
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr R.bound) hr)
      apply union_bound
      intro t ht
      exact bad_bound hc hD R.pack (R.supports t ht).1
        (fun x hx => (mem_filter.mp (R.fromF x hx)).2) ε he hdecay
    _ = _ := by rw [card_univ, Fintype.card_fin]; unfold r; ring

/-- An obstruction-free clique and a sufficiently small exceptional set
give a concrete violation of strict separation. -/
theorem collision (hc : 2 ≤ c) (K : Finset V) (haf : ∀ a ∈ forbidden C hD c, ¬a ⊆ K)
    (ε : ℝ) (he : 0 ≤ ε)
    (hdecay : ∀ m : ℕ, D ≤ m * c → (1 - 1 / (c : ℝ)^c) ^ m ≤ ε)
    (hbudget : (s : ℝ) * ((2 * D)^c : ℕ) * ε < 1 / (c : ℝ)^c) :
    ∃ χ : V → Fin c, C.eval (clique K) ≤ C.eval (color χ) := by
  obtain ⟨a,ha,_,ha'⟩ := positive_reading C hD K haf C.out
  let H := (colors V c).filter (fun χ => Set.InjOn χ a.1)
  have hc' : 0 < c := by omega
  have hpos : (0 : ℝ) < (colors V c).card := by
    have hne : (colors V c).Nonempty := ⟨fun _ => ⟨0,hc'⟩,mem_univ _⟩
    exact_mod_cast card_pos.mpr hne
  have hlt : ((exceptions C hD c).card : ℝ) < H.card := by
    refine lt_of_le_of_lt (exceptions_bound C hD hc' ε he hdecay) ?_
    have h := mul_lt_mul_of_pos_left hbudget hpos
    rw [← mul_div_assoc, mul_one] at h
    exact h.trans_le (hit_output hc' _ (tests_small C hD hc _ _ ha))
  obtain ⟨χ,hχ,hgood⟩ := exists_mem_not_mem_of_card_lt_card
    (show (exceptions C hD c).card < H.card by exact_mod_cast hlt)
  exact ⟨χ, ha'.trans (negative_reading C hD χ hgood _ _ ha (mem_filter.mp hχ).2)⟩

end
end Comparison.Direct
