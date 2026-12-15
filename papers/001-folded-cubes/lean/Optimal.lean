import Binary
import Comparison
import Recovery

/-! Theorem 1, all three clauses in the original coordinates and units. -/
namespace CubeBound
noncomputable section
open Fold

theorem optimal_codes (k : ℕ) (hk : k ≥ 1) (Q : Type) [Fintype Q]
    (q : 1 < Fintype.card Q) :
    (∀ C : Set (V k → Q), StorageCode k C →
      symbols (Fintype.card Q) (Nat.card C) ≤ ((4:ℝ)^k + 2^k) / 2) ∧
    (∀ (Γ : Type) (L : (V k → Q) → Γ), Broadcast k L →
      ((4:ℝ)^k - 2^k) / 2 ≤ symbols (Fintype.card Q) (Nat.card (Set.range L))) ∧
    (∀ m : ℕ, Fintype.card Q = 2^m →
      ∃ (C : Set (V k → Q)) (L : (V k → Q) → Binary.Rows k → Binary.Block m),
        StorageCode k C ∧ Broadcast k L ∧
        symbols (Fintype.card Q) (Nat.card C) = ((4:ℝ)^k + 2^k) / 2 ∧
        symbols (Fintype.card Q) (Nat.card (Set.range L)) = ((4:ℝ)^k - 2^k) / 2) := by
  refine ⟨fun _ h => storage_symbols q h,fun _ _ h => broadcast_symbols q h,?_⟩
  intro m hm
  obtain ⟨C,L,hc,hl,ec,el⟩ := Binary.attain hk hm
  haveI : Nonempty C := hc.1.to_subtype
  haveI : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty (Set.range L) :=
    ⟨Set.rangeFactorization L (fun _ => Classical.arbitrary Q)⟩
  have pc : 0 < Nat.card C := Nat.card_pos
  have pl : 0 < Nat.card (Set.range L) := Nat.card_pos
  have sub : (2:ℕ)^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
  exact ⟨C,L,hc,hl,le_antisymm (storage_symbols q hc)
    (by simpa using (le_symbols_iff q pc).mpr ec.ge),
    le_antisymm (by simpa [Nat.cast_sub sub] using (symbols_le_iff q pl).mpr el.le)
      (broadcast_symbols q hl)⟩

/-- At seven dimensions both optima are attained over the two-letter alphabet. -/
theorem folded_seven :
    (∀ C : Set (V 3 → Bool), StorageCode 3 C → symbols 2 (Nat.card C) ≤ 36) ∧
    (∀ (Γ : Type) (L : (V 3 → Bool) → Γ), Broadcast 3 L →
      28 ≤ symbols 2 (Nat.card (Set.range L))) ∧
    (∃ (C : Set (V 3 → Bool)) (L : (V 3 → Bool) → Binary.Rows 3 → Binary.Block 1),
       StorageCode 3 C ∧ Broadcast 3 L ∧
       symbols 2 (Nat.card C) = 36 ∧ symbols 2 (Nat.card (Set.range L)) = 28) := by
  obtain ⟨u,l,a⟩ := optimal_codes 3 (by decide) Bool (by decide)
  have bound := And.intro u (And.intro l (a 1 (by decide)))
  norm_num at bound ⊢
  exact bound


/-- The extra bit is fixed to false, which is an actual section of rep. -/
theorem representatives (k : ℕ) (x : V k) :
    rep k (x,false) = x ∧ Fintype.card (V k) = 4^k := by
  exact ⟨rfl, by simp [V,word_count]⟩

theorem no_self_read (k : ℕ) (hk : k ≥ 1) (x : V k) : ¬FoldAdj k x x := by
  have he := (Binary.same_full k x x).mpr rfl
  unfold FoldAdj
  omega

/-- All six rows of the comparison table, including the previous bound. -/
theorem comparison_table :
    ([1,2,3,4,5,6] : List ℕ).map
      (fun k => (2*k+1, 4^k, earlier k / 2, Binary.stored k, Binary.sent k)) =
    [(3,4,3,3,1), (5,16,10,10,6), (7,64,38,36,28), (9,256,146,136,120),
      (11,1024,572,528,496), (13,4096,2248,2080,2016)] := by decide

#print axioms representatives
#print axioms no_self_read
#print axioms comparison_table
#print axioms optimal_codes
#print axioms folded_seven
end
end CubeBound
