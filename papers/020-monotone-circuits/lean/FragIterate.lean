import FragTags
import Mathlib.Data.Nat.Log

/-! Iterating the posterior step with an exact final product density. -/

noncomputable section
namespace Frag
open Finset
variable {V X I : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I]
  {row : X → Finset V} {π f : X → ℝ} {μ : I → ℝ} {x : I → X × X}
  {W : Finset V} {p q R b e : ℝ} {j L r : ℕ}

omit [Fintype X] [Fintype I] in
lemma OrderCost.pre (ho : OrderCost f b e) (g : I → X) :
    OrderCost (fun i => f (g i)) b e := by
  rcases ho with h|⟨h,h',h''⟩
  · exact Or.inl h
  · exact Or.inr ⟨h,h',fun i k => h'' _ _⟩

lemma State.join (h : State R row π f W j μ x) (hj : L < j)
    (hp : 0 < p) (h1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : 0 < R) (hpr : (2:ℝ)^24 ≤ p * R) (ho : OrderCost f b e) (hb : 0 < b)
    {K : Finset V → Finset V → X × X → ℝ}
    (hk : ∀ B, Joint row π f (W ∪ B) (j/2) L r (nextLaw μ x row W p f b j B)
      (nextTags x) q b e (K B)) :
    Joint row π f W j L (r+1) μ x (p*(1-q)+q) b e (glue p K) := by
  let ν := nextLaw μ x row W p f b j
  refine ⟨glue_nn hp h1 (fun B => (hk B).nn), ?_, ?_, ?_, ?_⟩
  · intro U a ha
    obtain ⟨B,C,hbc,rfl⟩ := glue_pos hp h1 ha
    rw [← union_assoc]
    exact (hk B).good C a hbc
  · intro g hg U
    exact glue_row hp h1 hq hq1 (fun a : X × X => g a.1) (fun B => ∑ a, ν B a * g (x a.1).1)
      (fun B => step_row (g := fun i => g (x i).1) h.frag hp B (fun i => hg _))
      (fun B C => (hk B).fst g hg C) U
  · intro g hg
    rw [glue_total p K (fun a => g a.2)]
    calc
      _ ≤ ∑ B, ber p B * ((b⁻¹)^r * ∑ a, ν B a * g (x a.2).2) := by
        exact sum_le_sum fun B _ =>
          mul_le_mul_of_nonneg_left ((hk B).snd g hg) (ber_nn hp.le h1 _)
      _ ≤ _ := by
        simp_rw [mul_left_comm (ber p _) ((b⁻¹)^r)]
        rw [← mul_sum _ _ ((b⁻¹)^r), pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (step_col_test (g := fun i => g (x i).2) h.frag hp h1 hb (fun _ => hg _))
          (by positivity)
  · rw [glue_mass]
    have hround : (∑ B, ber p B * ((∑ i, μ i) - ∑ a, ν B a)) ≤
        e + (tiny (5*j) + b⁻¹ * tiny (6*j)) :=
      round_loss h.frag hp h1 hR hpr (fun i hi => (h.good i hi).size)
        (ho.pre (fun i => (x i).2)) hb
    have hnext : (∑ B, ber p B * ((∑ a, ν B a) - ∑ C, ∑ a, K B C a)) ≤
        (r:ℝ) * e + fee b L (j/2) := by
      refine le_trans (sum_le_sum fun B _ =>
        mul_le_mul_of_nonneg_left ((hk B).cost) (ber_nn hp.le h1 B)) ?_
      rw [← sum_mul, ber_sum, one_mul]
    simp only [mul_sub, sum_sub_distrib] at hround hnext
    rw [← sum_mul, ber_sum, one_mul] at hround
    rw [Nat.cast_add, Nat.cast_one]
    linarith [fee_step hb hj]

/-- At most r rounds suffice if j < 2^r. Each active round uses fresh
Bernoulli(p), leaving the full remaining density for the recursive call. -/
theorem iterate (r L : ℕ) (hR : 0 < R) (hp : 0 < p) (hpr : (2:ℝ)^24 ≤ p * R)
    (ho : OrderCost f b e) (hb : 0 < b) (hb1 : b ≤ 1)
    (h : State R row π f W j μ x) (hj : j < 2^r) (hq : r*p ≤ q) (hq1 : q ≤ 1) :
    ∃ K, Joint row π f W j L r μ x q b e K := by
  induction r generalizing I j W q with
  | zero =>
    exact h.stop (by simp at hj; omega) (by simpa using hq)
      hq1 hb hb1 (ho.nn hb) _
  | succ r ih =>
    by_cases hL : j ≤ L
    · exact h.stop hL (le_trans (by positivity) hq) hq1 hb hb1 (ho.nn hb) _
    rw [Nat.cast_succ] at hq
    obtain ⟨hp1,q',hq',hq1',hr',hqeq⟩ := split_rate hp hq1 hq
    rw [pow_succ] at hj
    have hh : j/2 < 2^r := by omega
    choose K hk using (fun B => ih (h.next hp b B) hh hr' hq1')
    rw [← hqeq]
    exact ⟨glue p K, h.join (lt_of_not_ge hL) hp hp1 hq' hq1' hR hpr ho hb hk⟩

def rounds (N : ℕ) := Nat.log 2 N + 1

lemma rounds_ok (N : ℕ) : N < 2^(rounds N) := Nat.lt_pow_succ_log_self (by decide) N

/-- Starting with the two tags equal, there is a joint law for the full
mask with the stated order, marginal and loss bounds. -/
theorem joint_tags (h : Cap R π row) (hj : ∀ x, 0 < π x → (row x).card ≤ j)
    (hR : 0 < R) (hq : (rounds j : ℝ) * 2^24 ≤ q*R) (hq1 : q ≤ 1)
    (ho : OrderCost f b e) (hb : 0 < b) (hb1 : b ≤ 1) (L : ℕ) :
    ∃ K, Joint row π f ∅ j L (rounds j) π (fun i => (i,i)) q b e K := by
  have hs : State R row π f ∅ j π (fun i => (i,i)) := by
    refine ⟨h, fun i hi => ⟨hi,hi,le_rfl, ?_, ?_⟩⟩
    · simp [rem]
    · simpa [rem] using hj i hi
  refine iterate _ _ hR (p := 2^24/R) (by positivity) ?_ ho hb hb1 hs (rounds_ok j) ?_ hq1
  · rw [div_mul_cancel₀ _ hR.ne']
  · rwa [← mul_div_assoc, div_le_iff₀ hR]

end Frag
