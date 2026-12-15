import Folded

namespace CubeBound
noncomputable section
open Real Fold
open scoped Classical

variable {Q Γ : Type} [Fintype Q] {k : ℕ}

/-- The codewords are all the elements of a set, with no restriction
on linearity or on the distribution of their coordinate values. -/
def StorageCode (k : ℕ) (C : Set (V k → Q)) : Prop :=
  C.Nonempty ∧ ∀ i, ∀ x ∈ C, ∀ y ∈ C,
    (∀ j, FoldAdj k i j → x j = y j) → x i = y i

/-- Zero error on the entire input space. Γ need not be finite. -/
def Broadcast (k : ℕ) (L : (V k → Q) → Γ) : Prop :=
  ∀ i x y, L x = L y → (∀ j, FoldAdj k i j → x j = y j) → x i = y i

theorem storage_card (q : 1 < Fintype.card Q)
    {C : Set (V k → Q)} (h : StorageCode k C) :
    Nat.card C ^ 2 ≤ Fintype.card Q ^ (4^k + 2^k) := by
  let encode : C → V k → Q := fun x i => x.1 (T k i)
  rw [Nat.card_eq_fintype_card]
  apply storage_bound k encode q
  · intro x y he
    apply Subtype.ext
    funext j
    simpa [encode] using congrFun he (T k j)
  · intro i x y eq
    apply h.2 (T k i) _ x.2 _ y.2
    intro j hj
    have e := (change_coordinates k _ _).mp hj
    rw [T_invol] at e
    simpa [encode] using eq _ e

theorem broadcast_card (q : 1 < Fintype.card Q)
    {L : (V k → Q) → Γ} (h : Broadcast k L) :
    Fintype.card Q ^ (4^k - 2^k) ≤ Nat.card (Set.range L) ^ 2 := by
  let send (x : V k → Q) : Set.range L :=
    Set.rangeFactorization L (x ∘ T k)
  have hc : Decodes k send := by
    intro i x y hxy eq
    have ans := h (T k i) (x ∘ T k) (y ∘ T k) (congrArg Subtype.val hxy) (by
      intro j hj
      have e := (change_coordinates k _ _).mp hj
      rw [T_invol] at e
      exact eq _ e)
    simpa using ans
  rw [Nat.card_eq_fintype_card]
  simpa using hint_bound k send q hc

/-- Storage and cost in alphabet symbols, using the change of base formula. -/
def symbols (q n : ℕ) : ℝ := log n / log q

theorem symbols_le_iff {q n b : ℕ} (hq : 1 < q) (hn : 0 < n) :
    symbols q n ≤ (b : ℝ) / 2 ↔ n^2 ≤ q^b := by
  have hp : (1:ℝ) < q := by exact_mod_cast hq
  have p : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := log_pos hp
  have cast : n^2 ≤ q^b ↔ (n:ℝ)^2 ≤ (q:ℝ)^b := by norm_cast
  rw [cast, ← log_le_log_iff (pow_pos p _) (pow_pos (by linarith : 0 < (q:ℝ)) _),
    log_pow, log_pow, symbols, div_le_iff₀ hl]
  push_cast
  constructor <;> intro <;> linarith

theorem le_symbols_iff {q n b : ℕ} (hq : 1 < q) (hn : 0 < n) :
    (b : ℝ) / 2 ≤ symbols q n ↔ q^b ≤ n^2 := by
  have hp : (1:ℝ) < q := by exact_mod_cast hq
  have p : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl := log_pos hp
  have cast : q^b ≤ n^2 ↔ (q:ℝ)^b ≤ (n:ℝ)^2 := by norm_cast
  rw [cast, ← log_le_log_iff (pow_pos (by linarith : 0 < (q:ℝ)) _) (pow_pos p _),
    log_pow, log_pow, symbols, le_div_iff₀ hl]
  push_cast
  constructor <;> intro <;> linarith

theorem storage_symbols (q : 1 < Fintype.card Q)
    {C : Set (V k → Q)} (h : StorageCode k C) :
    symbols (Fintype.card Q) (Nat.card C) ≤ ((4:ℝ)^k + 2^k) / 2 := by
  haveI : Nonempty C := h.1.to_subtype
  have hp : 0 < Nat.card C := Nat.card_pos
  simpa using (symbols_le_iff q hp).mpr (storage_card q h)

theorem broadcast_symbols (q : 1 < Fintype.card Q)
    {L : (V k → Q) → Γ} (h : Broadcast k L) :
    ((4:ℝ)^k - 2^k) / 2 ≤ symbols (Fintype.card Q) (Nat.card (Set.range L)) := by
  haveI : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty (Set.range L) :=
    ⟨Set.rangeFactorization L (fun _ => Classical.arbitrary Q)⟩
  have hp : 0 < Nat.card (Set.range L) := Nat.card_pos
  have sub : (2:ℕ)^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
  simpa [Nat.cast_sub sub] using (le_symbols_iff q hp).mpr (broadcast_card q h)

#print axioms storage_card
#print axioms broadcast_card
#print axioms storage_symbols
#print axioms broadcast_symbols

end
end CubeBound
