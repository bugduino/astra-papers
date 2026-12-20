import IntervalTail
namespace Astra.Finite.Interval
noncomputable section
open Classical Finset Lex
variable {I X : Type} [Fintype I] [Nonempty I] {S T : Set X} {K : Space I}
    {l : Tape I X} {k ell g R h d b n : ℕ}

structure Plan (K : Space I) (ell g R h d : ℕ) : Prop where
  far : Apart K h
  rob : Robust K g ell R h
  cost : ell * R = g
  hn : 0 < g
  p : 0 < ell
  size : h ≤ Fintype.card I
  budget : 2*Fintype.card I*(4*R+2*R) ≤ d*h

def slow (l : Tape I X) (g : ℕ) (S T : Set X) :=
  g ≤ count T l ∧ count S l < count T l + g

theorem window (p : Plan K ell g R h d) (ord : Ordered l) (safe : Safe S K l)
    {leaf} (path : Path l d S leaf) :
    2^(4*R) * ntrue (fun a => slow l g S (leaf a)) ≤ (Fintype.card I : ℝ)^d := by
  let k := count S l
  let b := k - 2*g
  have he := residual b ord p.far p.rob p.cost.le p.hn p.p p.size safe
    (Credit.initial K ell S l (le_refl k)) path
  have hh : ntrue (fun a => slow l g S (leaf a)) ≤ heavy (max g (b+g)) l leaf := by
    unfold ntrue heavy
    apply sum_le_sum
    intro a _
    split_ifs with h1 h2 h2 <;> try norm_num
    unfold slow at h1; unfold b k at h2; omega
  have hdiv : k/ell ≤ b/ell + 2*R := by
    have hu : k ≤ b+ell*(2*R) := by
      rw [mul_left_comm ell 2,p.cost]; unfold b; omega
    exact (Nat.div_le_div_right (c:=ell) hu).trans_eq (Nat.add_mul_div_left b _ p.p)
  have tail := half_life Fintype.card_pos p.size p.budget
  rw [pow_add] at tail
  have comp : 0 ≤ (Fintype.card I:ℝ)-h/2 := by
    have hh : (h:ℝ) ≤ Fintype.card I := by exact_mod_cast p.size
    linarith [Nat.cast_nonneg (α:=ℝ) h]
  refine le_of_mul_le_mul_left ?_ (show 0 < (2:ℝ)^(b/ell) by positivity)
  have e : (2:ℝ)^(k/ell) ≤ 2^(b/ell)*2^(2*R) := by
    rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) hdiv
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hh (by positivity)).trans he) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity)) ?_
  convert mul_le_mul_of_nonneg_left tail (show (0:ℝ) ≤ 2^(b/ell) by positivity) using 1
  ring
#print axioms window
end
end Astra.Finite.Interval
