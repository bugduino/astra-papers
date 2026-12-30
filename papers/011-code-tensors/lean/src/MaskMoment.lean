import PrefixCompletion

noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical
variable {R A Ω : Type} [Fintype Ω] {K : Finset R}

def requiredCells (K : Finset R) (U M : R → Finset A) : ℝ :=
  if ∀ i ∈ K, U i ⊆ M i then 1 else 0

def mass (K : Finset R) (θ : ℝ) (U : R → Finset A) : ℝ :=
  ∏ i ∈ K, θ^(U i).card

/-- Joint inclusion probabilities, including the empty event of requirements. -/
def Independent (K : Finset R) (θ : ℝ) (μ : Ω → ℝ) (M : Ω → R → Finset A) : Prop :=
  ∀ U, ∑ ω, μ ω * requiredCells K U (M ω) = mass K θ U

variable [DecidableEq A]

theorem hit_insert (U M : R → Finset A) (x : R → A) :
    requiredCells K U M * requiredCells K (fun i => {x i}) M = requiredCells K (fun i => insert (x i) (U i)) M := by
  have E : (∀ i ∈ K, insert (x i) (U i) ⊆ M i) ↔
      (∀ i ∈ K, U i ⊆ M i) ∧ (∀ i ∈ K, ({x i} : Finset A) ⊆ M i) := by
    simp only [insert_subset_iff, singleton_subset_iff, forall_and, and_comm]
  unfold requiredCells
  simp only [E]
  split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto

theorem mass_insert (U : R → Finset A) (x : R → A) (θ : ℝ) :
    mass K θ (fun i => insert (x i) (U i)) =
    mass K θ U * ∏ i ∈ K, if x i ∈ U i then (1:ℝ) else θ := by
  unfold mass
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : x i ∈ U i
  · simp [h]
  · simp [h,card_insert_of_not_mem,pow_succ]

variable [Fintype R] [DecidableEq R]
  {r : ℕ} {I T : Finset R} {S : R → Finset A} {n θ : ℝ}
  {C : HalfCode R A r} {V : Finset ↥C.words} {μ : Ω → ℝ} {M : Ω → R → Finset A}

def survivors (K : Finset R) (V : Finset ↥C.words) (M : R → Finset A) : ℝ :=
  ∑ x ∈ V, requiredCells K (fun i => {x.val i}) M

theorem historyMoment (f : Fibre I S T V) (dis : Disjoint T I)
    (lo : r ≤ T.card + I.card) (hi : T.card + K.card ≤ r)
    (ki : Disjoint K I) (kt : Disjoint K T)
    (p : 0 < θ) (inv : θ*n = 1) (level : ∏ i ∈ I, θ * (S i).card ≤ 1)
    (law : Independent K θ μ M) (u s : ℕ) (U : R → Finset A)
    (size : ∀ i ∈ K, (U i).card ≤ s) :
    (∑ ω, μ ω * requiredCells K U (M ω) * (survivors K V (M ω))^u) ≤
    mass K θ U * (((s+1).ascFactorial u : ℝ)^K.card * (n^(r-T.card-K.card))^u) := by
  have hn : 0 < n := pos_of_mul_pos_right (by rw [inv]; norm_num : 0 < θ*n) p.le
  induction u generalizing s U with
  | zero => simp [law U]
  | succ u ih =>
    let B := n^(r-T.card-K.card)
    let L := ((s+1+1).ascFactorial u : ℝ)^K.card * B^u
    have hL : 0 ≤ L := by unfold L B; positivity
    have hm : 0 ≤ mass K θ U := prod_nonneg (fun _ _ => by positivity)
    have hfac : ((s+1).ascFactorial (u+1) : ℝ) =
        ((s:ℝ)+1) * ((s+1+1).ascFactorial u : ℝ) := by
      exact_mod_cast (Nat.ascFactorial_succ.trans (Nat.succ_ascFactorial (s+1) u).symm)
    calc
      _ = ∑ x ∈ V, ∑ ω, μ ω * requiredCells K (fun i => insert (x.val i) (U i)) (M ω) *
              (survivors K V (M ω))^u := by
        rw [sum_comm]
        apply sum_congr rfl
        intro ω _
        rw [pow_succ]
        unfold survivors
        rw [← mul_assoc, mul_sum]
        apply sum_congr rfl
        intro x _
        rw [← hit_insert]
        ring
      _ ≤ ∑ x ∈ V, mass K θ (fun i => insert (x.val i) (U i)) * L := by
        apply sum_le_sum
        intro x _
        apply ih (s+1)
        intro i hi
        exact (card_insert_le _ _).trans (Nat.add_le_add_right (size i hi) 1)
      _ = mass K θ U * (∑ x ∈ V, ∏ i ∈ K, if x.val i ∈ U i then (1:ℝ) else θ) * L := by
        simp_rw [mass_insert U _ θ]
        rw [← sum_mul, ← mul_sum]
      _ ≤ mass K θ U * (((s:ℝ)+1)^K.card * B) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (nextWord f dis lo hi ki kt p inv level U s size) hm) hL
      _ = _ := by
        rw [hfac, mul_pow, pow_succ B]
        unfold L
        ring

theorem factorialMoment (f : Fibre I S T V) (dis : Disjoint T I)
    (lo : r ≤ T.card + I.card) (hi : T.card + K.card ≤ r)
    (ki : Disjoint K I) (kt : Disjoint K T)
    (p : 0 < θ) (inv : θ*n = 1) (level : ∏ i ∈ I, θ * (S i).card ≤ 1)
    (law : Independent K θ μ M) (u : ℕ) :
    (∑ ω, μ ω * (survivors K V (M ω))^u) ≤
    (u.factorial : ℝ)^K.card * (n^(r-T.card-K.card))^u := by
  simpa [mass,requiredCells,Nat.one_ascFactorial] using
    historyMoment f dis lo hi ki kt p inv level law u 0 (fun _ => ∅) (by simp)

end Candidate.Mask
