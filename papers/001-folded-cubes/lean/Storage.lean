import HintLowerBound

/-!
For a finite set of messages Ω and an injective encoder into words on the
vertices, local recovery bounds |Ω|. This proof uses a uniform distribution
on the messages, not a uniform distribution on all assignments.
-/

namespace CubeBound
noncomputable section
open Real Uniform
open scoped Classical

variable {ι Ω β : Type}

private def readSet (x : Ω → ι → β) (S : Set ι) (w : Ω) :=
  obs (fun _ => ()) S (x w)

private theorem read_eq (x : Ω → ι → β) (S : Set ι) (u v : Ω) :
    readSet x S u = readSet x S v ↔ ∀ i ∈ S, x u i = x v i := by
  simp [readSet, obs_eq]

variable [Fintype Ω]

private theorem read_union (x : Ω → ι → β) (A T : Set ι) :
    ent (readSet x (A ∪ T)) = ent (joint (readSet x A) (readSet x T)) := by
  apply ent_eq
  intro u v
  simp only [joint, Prod.mk.injEq, read_eq, Set.mem_union]
  constructor
  · intro p
    exact ⟨fun i e => p i (.inl e), fun i e => p i (.inr e)⟩
  · rintro ⟨p,q⟩ i e
    exact e.elim (p i) (q i)

variable [Fintype ι] [Fintype β]

private def codeInfo (x : Ω → ι → β) (L : ℝ) (hp : 0 < L) : Info ι where
  h := fun S => (ent (readSet x S) - ent (fun _ : Ω => ())) / L
  nil := by
    have e : ent (readSet x ∅) = ent (fun _ : Ω => ()) := by
      apply ent_eq
      intro u v
      simp [read_eq]
    rw [e, sub_self, zero_div]
  mono := by
    intro A B e
    apply div_le_div_of_nonneg_right _ hp.le
    apply sub_le_sub_right
    apply ent_mono
    intro u v h
    exact (read_eq _ _ _ _).mpr fun i hi => (read_eq _ _ _ _).mp h i (e hi)
  dr := by
    intro T A B e
    obtain ⟨d,hd⟩ := forget (fun _ : ι → β => ()) e
    rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      read_union, read_union]
    apply div_le_div_of_nonneg_right _ hp.le
    exact diminishing (readSet x B) (readSet x T) (readSet x A) d (fun w => hd (x w))

/-- The cardinality form of the storage converse. Each encoded word is a
function on k pairs of bits. Knowing all entries indexed by words with at
most one agreeing bit determines the requested entry. -/
theorem storage_bound (k : ℕ) (x : Ω → Word Unit k → β)
    (q : 1 < Fintype.card β) (inj : Function.Injective x)
    (recover : ∀ i u v, (∀ j, same k i j ≤ 1 → x u j = x v j) → x u i = x v i) :
    Fintype.card Ω ^ 2 ≤ Fintype.card β ^ (4^k + 2^k) := by
  classical
  by_cases z : Fintype.card Ω = 0
  · simp [z]
  haveI : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  let L : ℝ := Fintype.card Ω * log (Fintype.card β)
  have no : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have b : 1 < (Fintype.card β : ℝ) := by exact_mod_cast q
  have hp : 0 < L := mul_pos no (log_pos b)
  have cap (i : Word Unit k) : (codeInfo x L hp).h {i} ≤ 1 := by
    have e : ent (readSet x {i}) = ent (joint (fun _ : Ω => ()) (fun w => x w i)) := by
      apply ent_eq
      intro u v
      simp [joint, read_eq]
    change (ent (readSet x {i}) - ent (fun _ : Ω => ())) / L ≤ 1
    rw [e, div_le_iff₀ hp, one_mul]
    exact cond_cap (fun _ : Ω => ()) (fun w => x w i)
  have recov (i : Word Unit k) :
      (codeInfo x L hp).c {i} {j | same k i j ≤ 1} = 0 := by
    let S := {j | same k i j ≤ 1}
    have e : ent (readSet x (S ∪ {i})) = ent (readSet x S) := by
      apply ent_eq
      intro u v
      rw [read_eq, read_eq]
      constructor
      · exact fun h j h' => h j (.inl h')
      · intro h j hj
        rcases hj with m | m
        · exact h j m
        · have ji : j = i := m
          subst j
          exact recover i u v h
    change (codeInfo x L hp).c {i} S = 0
    simp only [Info.c, codeInfo, e, sub_self]
  have all : ent (readSet x Set.univ) = 0 := by
    apply ent_inj
    intro u v e
    exact inj (funext fun i => (read_eq _ _ _ _).mp e i (Set.mem_univ _))
  have h := cube_bound Unit k (codeInfo x L hp) cap recov
  simp only [codeInfo, all, ent_const, sub_neg_eq_add, zero_add, Fintype.card_unit,
    Nat.cast_one, mul_one] at h
  rw [← mul_div_assoc, div_le_iff₀ hp] at h
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_pow,
    ← log_le_log_iff (pow_pos no _) (pow_pos (lt_trans zero_lt_one b) _), log_pow, log_pow,
    Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  push_cast
  apply (mul_le_mul_left no).mp
  dsimp [L] at h
  linarith only [h]

#print axioms storage_bound
end
end CubeBound
