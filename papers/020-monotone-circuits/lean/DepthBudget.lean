import DepthFrame

/-! Natural-logarithm deficiency accounts for full finite inputs with
designated fixed positions. This representation allows nonuniform
conditional laws on both sides. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical

variable {V D : Type} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]
  [Nonempty D] {P Q : Law (V → D)} {u v : ℕ} {a b : ℝ}

/-- The max-atom deficiency is at most a. -/
def Bound (P : Law (V → D)) (u : ℕ) (a : ℝ) :=
  ∀ x, P.wt x ≤ exp a * (Fintype.card D : ℝ)^u * (Law.uniform (V → D)).wt x

/-- Cost b for replacing P by Q and fixing v-u extra positions.
Cross multiplication also works when v is smaller than u. -/
def Cost (P Q : Law (V → D)) (u v : ℕ) (b : ℝ) :=
  ∀ x, Q.wt x * (Fintype.card D : ℝ)^u ≤
    exp b * (Fintype.card D : ℝ)^v * P.wt x

omit [DecidableEq D] in
theorem Bound.step (h : Bound P u a) (hc : Cost P Q u v b) :
    Bound Q v (a+b) := by
  intro x
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (Fintype.card D : ℝ)^u by positivity)
  refine (hc x).trans ((mul_le_mul_of_nonneg_left (h x) (by positivity)).trans_eq ?_)
  rw [exp_add]; ring

omit [DecidableEq D] in
theorem Bound.initial : Bound (Law.uniform (V → D)) 0 0 := by
  intro x
  simp

theorem Bound.nonneg (h : Bound P u a) (S : Finset (V × D))
    (hs : S.card = u) (hh : ∀ x, 0 < P.wt x → S ⊆ pointers x) :
    0 ≤ a := by
  have hc : Cap (Fintype.card D) (Law.uniform (V → D)).wt pointers := pointer_cap
  have he : 1 ≤ exp a := by
    calc
      1 = ∑ x, P.wt x := P.total.symm
      _ ≤ exp a * (Fintype.card D : ℝ)^u *
          mass (Law.uniform (V → D)).wt (fun x => S ⊆ pointers x) := by
        rw [mass,mul_sum]
        refine sum_le_sum ?_
        intro x _
        by_cases hx : 0 < P.wt x
        · rw [if_pos (hh x hx)]
          exact h x
        · split <;> first | exact h x | simpa using not_lt.mp hx
      _ ≤ exp a * (Fintype.card D : ℝ)^u * ((Fintype.card D : ℝ)^S.card)⁻¹ :=
        mul_le_mul_of_nonneg_left (cap_mass hc _) (by positivity)
      _ = _ := by rw [hs,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  exact one_le_exp_iff.mp he

omit [DecidableEq D] in
omit [Nonempty D] in
theorem Cost.refl (P : Law (V → D)) (u : ℕ) : Cost P P u u 0 := by
  intro x
  rw [exp_zero,one_mul,mul_comm]

omit [DecidableEq D] in
theorem Cost.trans {W : Law (V → D)} {w : ℕ}
    (h : Cost P Q u v a) (h' : Cost Q W v w b) :
    Cost P W u w (a+b) := by
  intro x
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (Fintype.card D : ℝ)^v by positivity)
  rw [mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right (h' x) (by positivity)) ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h x) (by positivity)).trans_eq ?_
  rw [exp_add]; ring

omit [DecidableEq D] in
theorem Cost.weaken (h : Cost P Q u v a) (he : a ≤ b) :
    Cost P Q u v b := by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by positivity)) (P.nn x))

omit [DecidableEq D] in
theorem Cost.support (h : Cost P Q u v a) : SubLaw Q P := by
  intro x hx
  exact pos_of_mul_pos_right
    ((mul_pos hx (by positivity)).trans_le (h x)) (by positivity)

omit [DecidableEq D] in
theorem cost_of_density (h : ∀ x, Q.wt x ≤ exp a * P.wt x) (hu : u ≤ v) :
    Cost P Q u v a := by
  intro x
  rw [mul_right_comm (exp a)]
  exact mul_le_mul (h x) (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos) hu)
    (by positivity) (mul_nonneg (exp_pos _).le (P.nn _))

omit [DecidableEq D] in
theorem restrict_cost {G : (V → D) → Prop} (hp : 0 < mass P.wt G)
    {A t : ℝ} (hA : 0 < A) (ht : 0 < t) (hm : t ≤ A ^ v * mass P.wt G) (u : ℕ) :
    Cost P (given P G hp) u (u+v)
      (-log t - v * log ((Fintype.card D : ℝ)/A)) := by
  have hn : (0 : ℝ) < Fintype.card D := by positivity
  intro x
  change Frag.restrict P.wt G x * _ ≤ _
  rw [exp_sub,exp_neg,exp_log ht,← log_pow,exp_log (by positivity),pow_add,div_pow]
  unfold Frag.restrict
  split
  · have h := mul_le_mul_of_nonneg_right hm (P.nn x)
    field_simp
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (Fintype.card D : ℝ)^u * (Fintype.card D : ℝ)^v by positivity)]
  · rw [zero_mul]
    exact mul_nonneg (by positivity) (P.nn x)

end Comparison.Depth
