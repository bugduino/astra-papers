import FragSpread

/-! Elementary finite-event operations used in the tagged-row lemmas. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {X Y V : Type*} [Fintype X] [Fintype V] [DecidableEq V]
  {π ν : X → ℝ} {P Q : X → Prop} {N L : ℕ}

def mass (π : X → ℝ) (P : X → Prop) : ℝ := ∑ x, if P x then π x else 0

def ind (P : X → Prop) (x : X) : ℝ := if P x then 1 else 0

omit [Fintype X] in
lemma ind_nn (P : X → Prop) (x : X) : 0 ≤ ind P x := by unfold ind; split <;> norm_num

lemma mass_ind (π : X → ℝ) (P : X → Prop) : mass π P = ∑ x, π x * ind P x := by
  simp [mass, ind, mul_ite]

lemma mass_nn (hn : ∀ x, 0 ≤ π x) (P : X → Prop) : 0 ≤ mass π P :=
  sum_nonneg fun x _ => by split <;> simp [hn]

lemma mass_pos (h : 0 < mass π P) : ∃ x, 0 < π x ∧ P x := by
  obtain ⟨x,hx⟩ := pos_sum h
  split at hx
  · exact ⟨x,hx,by assumption⟩
  · exact False.elim (lt_irrefl _ hx)

lemma mass_subset (hn : ∀ x, 0 ≤ π x) (h : ∀ x, 0 < π x → P x → Q x) :
    mass π P ≤ mass π Q := by
  refine sum_le_sum fun x _ => ?_
  rcases (hn x).eq_or_lt with h0|hx
  · simp [← h0]
  by_cases hp : P x
  · rw [if_pos hp, if_pos (h x hx hp)]
  · rw [if_neg hp]
    split <;> simp [hn]

lemma mass_le (hn : ∀ x, 0 ≤ π x) (P : X → Prop) : mass π P ≤ ∑ x, π x :=
  sum_le_sum fun x _ => by split <;> simp [hn]

lemma mass_neg (π : X → ℝ) (P : X → Prop) :
    mass π (fun x => ¬ P x) = (∑ x, π x) - mass π P := by
  unfold mass
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]

lemma mass_or (hn : ∀ x, 0 ≤ π x) (P Q : X → Prop) :
    mass π (fun x => P x ∨ Q x) ≤ mass π P + mass π Q := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : P x <;> by_cases k : Q x <;> simp [h,k,hn]

lemma mass_cover (hn : ∀ x, 0 ≤ π x) (S : Finset Y) (F : Y → X → Prop)
    (h : ∀ x, 0 < π x → P x → ∃ y ∈ S, F y x) :
    mass π P ≤ ∑ y ∈ S, mass π (F y) := by
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hnn (y : Y) (_ : y ∈ S) : (0:ℝ) ≤ if F y x then π x else 0 := by split <;> simp [hn]
  rcases (hn x).eq_or_lt with h0|hx
  · simp [← h0]
  by_cases hp : P x
  · obtain ⟨y,hy,hxy⟩ := h x hx hp
    rw [if_pos hp]
    exact (if_pos hxy).symm.le.trans (single_le_sum hnn hy)
  · rw [if_neg hp]
    exact sum_nonneg hnn

lemma mass_markov {f : X → ℝ} (hn : ∀ x, 0 ≤ π x) (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (h : ∀ x, 0 < π x → P x → t ≤ f x) : t * mass π P ≤ ∑ x, π x * f x := by
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rcases (hn x).eq_or_lt with h0|hx
  · simp [← h0]
  by_cases hp : P x
  · rw [if_pos hp, mul_comm]
    exact mul_le_mul_of_nonneg_left (h x hx hp) hx.le
  · rw [if_neg hp, mul_zero]
    exact mul_nonneg hx.le (hf _)

omit [DecidableEq V] in
lemma fail_mass (q : ℝ) (P : Finset V → Prop) : fail q P = mass (ber q) (fun W => ¬ P W) := by
  exact sum_congr rfl fun W _ => by by_cases h : P W <;> simp [h]

def small (V : Type*) [Fintype V] [DecidableEq V] (L : ℕ) :=
  (range (L+1)).biUnion fun i => powersetCard i (univ : Finset V)

lemma mem_small (T : Finset V) : T ∈ small V L ↔ T.card ≤ L := by
  simp [small, mem_powersetCard, Nat.lt_succ_iff]

lemma plus_one_le_two_pow (L : ℕ) : L + 1 ≤ 2^L := by
  induction L with
  | zero => simp
  | succ L ih => rw [pow_succ]; omega

lemma small_card (hN : 2 ≤ N) (hn : Fintype.card V ≤ N) (L : ℕ) :
    (small V L).card ≤ N^(2*L) := by
  unfold small
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ range (L+1), N^L := by
      refine sum_le_sum fun i hi => ?_
      rw [card_powersetCard, card_univ]
      refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hn i).trans ?_)
      exact Nat.pow_le_pow_right (by omega) (by simp at hi; omega)
    _ ≤ _ := by
      rw [sum_const, card_range, smul_eq_mul, two_mul, pow_add]
      exact Nat.mul_le_mul_right _ ((plus_one_le_two_pow L).trans (Nat.pow_le_pow_left hN _))

def cut (N i : ℕ) := ((N:ℝ)^i)⁻¹
lemma cut_pos (hN : 2 ≤ N) (i : ℕ) : 0 < cut N i := by
  have : 0 < N := by omega
  unfold cut
  positivity

lemma cut_reduce (hN : 2 ≤ N) (i j : ℕ) : (N:ℝ)^i * cut N (i+j) = cut N j := by
  have : 0 < N := by omega
  unfold cut
  rw [pow_add]
  field_simp

lemma count_cut (hN : 2 ≤ N) (hn : Fintype.card V ≤ N) (L k : ℕ) :
    ((small V L).card : ℝ) * cut N (2*L+k) ≤ cut N k := by
  have hc : ((small V L).card : ℝ) ≤ (N:ℝ)^(2*L) := by exact_mod_cast small_card hN hn L
  exact (mul_le_mul_of_nonneg_right hc (cut_pos hN _).le).trans (cut_reduce hN _ _).le

end Frag
