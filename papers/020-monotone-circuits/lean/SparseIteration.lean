import SparseIterationStep

/-! Iterating the uniform step. Charging the full exponent only after
the first u steps loses u steps, harmless for arbitrarily large fixed k. -/
noncomputable section
namespace Sparse
open Filter
open Real (log exp)
variable {u k i : ℕ} {S N β η H : ℝ}

def rateAt (S : ℝ) (i : ℕ) := if i = 0 then (1:ℝ)/2 else S^i

def exponent (u : ℕ) (β η : ℝ) (i : ℕ) :=
  1 + (2*(i:ℝ)+1)*η - (((i-u : ℕ) : ℝ)*β*u)

def loss (u : ℕ) (β : ℝ) (i : ℕ) : ℝ := if u ≤ i then β*u else 0

theorem rateAt_bounds (hS : 0 < S) (hS' : S ≤ 1/2) (i : ℕ) :
    0 < rateAt S i ∧ rateAt S i ≤ 1/2 := by
  by_cases hi : i = 0
  · simp [rateAt,hi]
  · rw [rateAt,if_neg hi]
    exact ⟨pow_pos hS _,(pow_le_of_le_one hS.le (by linarith) hi).trans hS'⟩

theorem rateAt_step (hS : 0 < S) (i : ℕ) :
    rateAt S (i+1) ≤ 2*rateAt S i*S := by
  unfold rateAt
  rw [if_neg (Nat.succ_ne_zero _),pow_succ]
  apply mul_le_mul_of_nonneg_right _ hS.le
  split
  · rename_i h; rw [h]; norm_num
  · linarith [pow_pos hS i]

theorem rateAt_loss (hu : 0 < u) (hn : 1 < N) (hβ : 0 < β) (i : ℕ) :
    max (rateAt (N^(-β)) i) ((N^(-β))^u) ≤ N^(-loss u β i) := by
  have hn' : 0 < N := by linarith
  have hS := Real.rpow_pos_of_pos hn' (-β)
  have hS' := Real.rpow_lt_one_of_one_lt_of_neg hn (neg_neg_of_pos hβ)
  unfold loss
  split
  · rename_i hi
    rw [← neg_mul,Real.rpow_mul_natCast hn'.le,rateAt,if_neg (by omega : i ≠ 0)]
    exact max_le (pow_le_pow_of_le_one hS.le hS'.le hi) le_rfl
  · rw [neg_zero,Real.rpow_zero]
    apply max_le _ (pow_le_one₀ hS.le hS'.le)
    unfold rateAt
    split; norm_num; exact pow_le_one₀ hS.le hS'.le

theorem exponent_step (u i : ℕ) (β η : ℝ) :
    exponent u β η (i+1) = 2*η + (-loss u β i + exponent u β η i) := by
  unfold exponent loss
  by_cases hi : u ≤ i
  · rw [if_pos hi,show i+1-u = i-u+1 by omega]
    push_cast; ring
  · rw [if_neg hi,show i+1-u = 0 by omega,show i-u = 0 by omega]
    push_cast; ring

theorem exponent_floor (hi : i < k) (hβ : 0 < β) (hη : 0 < η) (u : ℕ) :
    -(k*β*u) ≤ -loss u β i + exponent u β η i := by
  rw [← sub_eq_iff_eq_add'.mpr (exponent_step u i β η)]
  unfold exponent
  have he : (((i+1-u:ℕ):ℝ)) ≤ k := by exact_mod_cast (show i+1-u ≤ k by omega)
  push_cast
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hβ.le) (Nat.cast_nonneg u),
    mul_nonneg (Nat.cast_nonneg i) hη.le]

theorem propagate (hu : 0 < u) (hn : 1 < N) (hβ : 0 < β) (hη : 0 < η)
    (hl : 2 ≤ N^η) (hi : i < k) (hH : H / rateAt (N^(-β)) i ≤ N^(exponent u β η i)) :
    budgetStep (rateAt (N^(-β)) i) (N^(-β)) H η (k*β*u) N u ≤
      N^(exponent u β η (i+1)) := by
  have hn' : 0 < N := by linarith
  have hmax := rateAt_loss hu hn hβ i
  have hr : 0 ≤ max (rateAt (N^(-β)) i) ((N^(-β))^u) :=
    le_trans (by positivity) (le_max_right _ _)
  let e := -loss u β i + exponent u β η i
  have he := Real.rpow_le_rpow_of_exponent_le hn.le (exponent_floor hi hβ hη u)
  have hh : max (rateAt (N^(-β)) i) ((N^(-β))^u) * (H / rateAt (N^(-β)) i) ≤ N^e := by
    unfold e
    rw [Real.rpow_add hn']
    exact (mul_le_mul_of_nonneg_left hH hr).trans
      (mul_le_mul_of_nonneg_right hmax (by positivity))
  rw [exponent_step,Real.rpow_add hn',show 2*η = η+η by ring,Real.rpow_add hn',mul_assoc (N^η)]
  unfold budgetStep
  exact mul_le_mul_of_nonneg_left
    ((add_le_add hh he).trans (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right hl (by positivity)))
    (by positivity)

theorem iterate {V : Type*} [Fintype V] [LinearOrder V] {μ : Law (Finset V)}
    (hu : 0 < u) (hN : Fintype.card V ≤ N) (hn : 1 < N) (hβ : 0 < β) (hη : 0 < η)
    (hl : 2 ≤ N^η) (hS : N^(-β) ≤ 1/2)
    (step : ∀ {p q : ℝ} (A : Tilt p μ) (B : Tilt q μ), q ≤ 1/2 → q ≤ 2*p*N^(-β) →
      Nonempty (Coupling μ q (q*budgetStep p (N^(-β)) A.cost η (k*β*u) N u)) ∧
      B.cost/q ≤ budgetStep p (N^(-β)) A.cost η (k*β*u) N u)
    (i : ℕ) (hi : i ≤ k) (B : Tilt (rateAt (N^(-β)) i) μ) :
    B.cost / rateAt (N^(-β)) i ≤ N^(exponent u β η i) ∧
      (0 < i → Nonempty (Coupling μ (rateAt (N^(-β)) i)
        (rateAt (N^(-β)) i * N^(exponent u β η i)))) := by
  have hn' : 0 < N := by linarith
  have hpos := Real.rpow_pos_of_pos hn' (-β)
  induction i with
  | zero =>
    have hh : B.cost ≤ (Fintype.card V:ℝ)*log 2 := optimal_base B.plan B.opt
    have hc : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    refine ⟨?_,fun h => False.elim (Nat.lt_irrefl _ h)⟩
    rw [show exponent u β η 0 = 1+η by simp [exponent],Real.rpow_add hn',Real.rpow_one]
    change B.cost / (1/2) ≤ N * N^η
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (Fintype.card V)),
      mul_le_mul_of_nonneg_left hl hn'.le]
  | succ i ih =>
    have hh := rateAt_bounds hpos hS i
    obtain ⟨A⟩ := tilt_exists μ hh.1 (hh.2.trans_lt half_lt)
    have h := step A B (rateAt_bounds hpos hS _).2 (rateAt_step hpos _)
    have h' := propagate hu hn hβ hη hl hi (ih (Nat.le_of_succ_le hi) A).1
    exact ⟨h.2.trans h', fun _ => Coupling.weaken h.1 (mul_le_mul_of_nonneg_left h' B.hp.le)⟩

end Sparse
