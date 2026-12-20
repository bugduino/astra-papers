import Savings
namespace Astra.Finite.Interval
noncomputable section
open Classical Finset
variable {I X : Type} [Fintype I] {S T : Set X} {K : Space I}
    {l : Tape I X} {k ell g R h d b : ℕ}

theorem residual (b : ℕ) (ord : Ordered l) (far : Apart K h) (rob : Robust K g ell R h)
    (cost : ell * R ≤ g) (hn : 0 < g) (p : 0 < ell) (size : h ≤ Fintype.card I)
    (safe : Safe S K l) (credit : Credit K ell g S l k)
    {leaf} (path : Path l d S leaf) :
    2^(b/ell) * heavy (max g (b+g)) l leaf ≤ 2^(k/ell) * (Fintype.card I - (h:ℝ)/2)^d := by
  let c : ℝ := Fintype.card I - (h:ℝ)/2
  have cp : 0 ≤ c := by
    have le : (h:ℝ) ≤ Fintype.card I := by exact_mod_cast size
    unfold c
    linarith [Nat.cast_nonneg (α:=ℝ) h]
  change _ ≤ 2^(k/ell)*c^d
  induction d generalizing S k with
  | zero =>
    simp only [heavy,pow_zero,mul_one,Fintype.sum_unique]
    split
    · rename_i he
      have hh := delay (credit.mono (path.sub default))
      have ht : b ≤ k := by omega
      rw [mul_one]
      exact pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_right ht)
    · rw [mul_zero]; positivity
  | succ d ih =>
    by_cases large : g ≤ count S l
    case neg =>
      have lt (a) : ¬max g (b+g) ≤ count (leaf a) l :=
        fun e => large ((le_max_left _ _).trans (e.trans (count_mono (path.sub a) l)))
      simp only [heavy,if_neg (lt _),sum_const_zero,mul_zero]
      positivity
    let A := univ.filter (Pays K ell g k S l)
    have hA : (h:ℝ) ≤ A.card := by
      exact_mod_cast progress ord safe far rob cost large hn credit
    let t := (2:ℝ)^(k/ell)*c^d
    have tn : 0 ≤ t := by unfold t; positivity
    rw [heavy_step,mul_sum]
    calc
      _ ≤ ∑ i : I, (t - if i ∈ A then t/2 else 0) := by
        apply sum_le_sum
        intro i _
        obtain ⟨T,sub,st,pa⟩ := path i
        by_cases hi : i ∈ A
        · rw [if_pos hi]
          obtain ⟨j,hj,hc⟩ := (mem_filter.mp hi).2 T sub st
          apply (ih (safe.restrict sub) hc pa).trans
          have b := mul_le_mul_of_nonneg_right (pow_budget hj p) (pow_nonneg cp d)
          unfold t
          linarith
        · rw [if_neg hi,sub_zero]
          exact ih (safe.restrict sub) (credit.mono sub) pa
      _ ≤ _ := by
        rw [sum_sub_distrib,← sum_filter]
        have e : univ.filter (fun i => i ∈ A) = A := by ext; simp
        rw [e,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,pow_succ]
        conv_rhs => rw [← mul_assoc]
        change _ ≤ t*c
        unfold c
        nlinarith
end
#print axioms residual
end Astra.Finite.Interval
