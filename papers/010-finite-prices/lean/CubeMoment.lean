import CubeShift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
namespace Astra.Walk
noncomputable section
open Classical Finset Real
variable {n d : ℕ}

lemma one_step {u : Cube n} (hu : u ≠ 0) (t : ℝ) :
    av (fun i => exp (t*char u i)) ≤ exp (t^2/2) := by
  let k := (exp t - exp (-t)) / 2
  have he (i) : exp (t*char u i) = cosh t + k*char u i := by
    unfold k
    rw [Real.cosh_eq]
    rcases sign_eq u i with e|e <;> rw [e] <;> simp only [mul_neg_one,mul_one] <;> ring
  simp only [he,add,const,scale,balanced hu,mul_zero,add_zero]
  exact Real.cosh_le_exp_half_sq _

lemma mix {I : Type} [Fintype I] (f : I → ℝ) (d : ℕ) :
    av (fun v : Fin d → I => ∏ i, f (v i)) = (av f)^d := by
  simp only [av,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow,Fintype.sum_pow]

def mg (u : Cube n) (t : ℝ) (v : Fin d → Cube n) := exp (t * ∑ i, char u (v i))

lemma many_steps {u : Cube n} (hu : u ≠ 0) (t : ℝ) :
    av (mg (d:=d) u t) ≤ exp (d*(t^2/2)) := by
  unfold mg
  simp only [mg,mul_sum,Real.exp_sum,Real.exp_nat_mul]
  rw [mix (fun i => exp (t*char u i))]
  have hh : 0 ≤ av (fun i => exp (t*char u i)) := by unfold av; positivity
  exact pow_le_pow_left₀ hh (one_step hu t) _

def both (u : Cube n) (v : Fin d → Cube n) :=
  if u = 0 then 0 else mg u (1/100) v + mg u (-1/100) v
lemma expected (n d : ℕ) :
    av (fun v : Fin d → Cube n => ∑ u, both u v) ≤ 2^n * (2*exp (d/20000)) := by
  rw [av_sum (fun u v => both u v)]
  calc
    _ ≤ ∑ _u : Cube n, 2 * exp (d/20000) := by
      apply sum_le_sum; intro u _
      by_cases h : u = 0
      · simp only [both,if_pos h,const]; positivity
      simp only [both,if_neg h,add]
      refine (add_le_add (many_steps h _) (many_steps h _)).trans (le_of_eq ?_)
      rw [two_mul]
      congr 2 <;> ring
    _ = _ := by simp [cube_card]
lemma rare {v : Fin d → Cube n} {u : Cube n}
    (hu : u ≠ 0) (hd : 0 < d) (bad : 1/100 < |bias v u|) :
    exp (d/10000) ≤ ∑ w, both w v := by
  have lo : ∀ w, 0 ≤ both w v := by intro w; unfold both mg; split <;> positivity
  refine le_trans ?_ (single_le_sum (f:=fun w => both w v) (fun w _ => lo w) (mem_univ u))
  dsimp only
  rw [both,if_neg hu,mg,mg]
  rw [bias,av,Fintype.card_fin,abs_div,abs_of_nonneg (show (0:ℝ) ≤ d by positivity),lt_div_iff₀ (by positivity)] at bad
  rcases lt_abs.mp bad with e|e
  · exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_left (exp_pos _).le)

lemma shifts (small : 20000*(n+1) < d) :
    ∃ v : Fin d → Cube n, ∀ u, u ≠ 0 → |bias v u| ≤ 1/100 := by
  by_contra! h
  have ht := expected n d
  have bad : ∀ v : Fin d → Cube n, exp (d/10000) ≤ ∑ w, both w v := by
    intro v
    obtain ⟨u,hu,fail⟩ := h v
    exact rare hu (by omega) fail
  have e := (avg_mono bad).trans ht
  rw [const] at e
  have hn : (20000:ℝ)*(n+1) < d := by exact_mod_cast small
  have lt : (2:ℝ)^(n+1) < exp (d/20000) := by
    have low : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    refine (pow_le_pow_left₀ (by norm_num) low (n+1)).trans_lt ?_
    rw [← exp_nat_mul,exp_lt_exp]; push_cast; linarith
  rw [pow_succ] at lt
  have up := mul_lt_mul_of_pos_right lt (exp_pos ((d:ℝ)/20000))
  rw [← Real.exp_add,show (d:ℝ)/20000+d/20000 = d/10000 by ring] at up
  linarith

#print axioms shifts
end
end Astra.Walk
