import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Real-variable steps in Proposition 3.1 of Study 016. -/

namespace ThreeSlices
noncomputable section

open Real

variable {x p q g j b c η : ℝ}

def halfPlus (x : ℝ) : ℝ := (1 + x) / 2

/-- At the Hölder exponents p and p/(p-1) these are g and j_* respectively. -/
def hMean (x p : ℝ) : ℝ := (halfPlus (x ^ p)) ^ (1 / p)

def hWeight (x g j b c : ℝ) : ℝ := x / (g ^ b * j ^ c) ^ (2 / (b + c))

def hBase (x g j η : ℝ) : ℝ := (g*j + x * (j/g) ^ η) / 2

theorem hMean_pos (hx : 0 < x) (p : ℝ) : 0 < hMean x p := by
  unfold hMean halfPlus
  positivity

theorem hBase_pos (hx : 0 < x) (hg : 0 < g) (hj : 0 < j) (η : ℝ) :
    0 < hBase x g j η := by
  unfold hBase
  positivity

/-- The arithmetic-geometric mean inequality for 1 and x^p, in logarithms. -/
private theorem hMean_log_bound (hx : 0 < x) (hp : 0 < p) :
    log x ≤ 2 * log (hMean x p) := by
  have ht : 0 < halfPlus (x^p) := by unfold halfPlus; positivity
  have hav : x^p ≤ (halfPlus (x^p)) ^ (2 : ℝ) := by
    rw [rpow_two]
    unfold halfPlus
    nlinarith [sq_nonneg (1 - x^p)]
  have he := log_le_log (rpow_pos_of_pos hx p) hav
  rw [log_rpow hx, log_rpow ht] at he
  rw [hMean, log_rpow ht]
  apply le_of_mul_le_mul_left _ hp
  convert he using 1
  field_simp

theorem hWeight_bounds (hx : 0 < x) (hp : 0 < p) (hq : 0 < q)
    (hb : 0 < b) (hc : 0 < c) :
    0 < hWeight x (hMean x p) (hMean x q) b c ∧
    hWeight x (hMean x p) (hMean x q) b c ≤ 1 := by
  have hg := hMean_pos hx p
  have hj := hMean_pos hx q
  have hd : 0 < (hMean x p)^b * (hMean x q)^c := by positivity
  unfold hWeight
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul, ← log_le_log_iff hx (by positivity), log_rpow hd,
    log_mul (by positivity) (by positivity), log_rpow hg, log_rpow hj]
  rw [div_mul_eq_mul_div, le_div_iff₀ (add_pos hb hc)]
  linarith only [mul_le_mul_of_nonneg_left (hMean_log_bound hx hp) hb.le,
    mul_le_mul_of_nonneg_left (hMean_log_bound hx hq) hc.le]

theorem hBase_eq (hx : 0 < x) (hg : 0 < g) (hj : 0 < j) (hb : 0 < b) (hc : 0 < c) :
    g*j * halfPlus (hWeight x g j b c) = hBase x g j ((b-c)/(b+c)) := by
  have h : g*j * hWeight x g j b c = x * (j/g)^((b-c)/(b+c)) := by
    unfold hWeight
    apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_mul (by positivity) (by positivity), log_mul hg.ne' hj.ne',
      log_div hx.ne' (by positivity), log_rpow (by positivity),
      log_mul (by positivity) (by positivity), log_rpow hg, log_rpow hj,
      log_mul hx.ne' (by positivity), log_rpow (by positivity), log_div hj.ne' hg.ne']
    have hbc := add_pos hb hc
    field_simp
    ring
  unfold halfPlus hBase
  rw [← h]
  ring

/-- The gap between the tangent at p = 2 and the secant from zero.
Use log t < t-1 for t = (1+x²)/2 and log(t/x²) ≤ t/x²-1. -/
private theorem hMean_log_gap (hx : 0 < x) (hx1 : x < 1) :
    0 < (x^(2 : ℝ) * log x / 2 / halfPlus (x^(2 : ℝ)) * 2 -
      log (halfPlus (x^(2 : ℝ))) * 1) / (2 : ℝ)^2 := by
  let z := x^(2 : ℝ)
  let t := halfPlus z
  have hz : 0 < z := rpow_pos_of_pos hx _
  have hz1 : z < 1 := by
    unfold z
    rw [rpow_two]
    nlinarith
  have ht : 0 < t := by unfold t halfPlus; positivity
  have ht1 : t < 1 := by unfold t halfPlus; linarith
  have h₁ := log_lt_sub_one_of_pos ht ht1.ne
  have h₂ := log_le_sub_one_of_pos (div_pos ht hz)
  rw [log_div ht.ne' hz.ne', show log z = 2 * log x from log_rpow hx _] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ hz.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hz.ne'] at h₃
  have htdef : 2 * t = 1 + z := by unfold t halfPlus; ring
  have h : t * log t < z * log x := by
    linarith only [h₁, h₃, htdef, congrArg (· * log t) htdef]
  apply div_pos _ (by norm_num)
  change 0 < z * log x / 2 / t * 2 - log t * 1
  field_simp
  linarith only [h]

private theorem hMean_deriv_pos (hx : 0 < x) (hx1 : x < 1) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (hMean x) d 2 := by
  have hpow := (hasStrictDerivAt_const_rpow hx 2).hasDerivAt
  have hlog := (((hpow.const_add 1).div_const 2).log (by dsimp; positivity))
  have hd := (hlog.div (hasDerivAt_id' (2 : ℝ)) (by norm_num)).exp
  have heq : hMean x = fun p : ℝ => exp (log (halfPlus (x^p)) / p) := by
    funext p
    rw [hMean, rpow_def_of_pos (by unfold halfPlus; positivity)]
    congr 1
    ring
  rw [heq]
  exact ⟨_, mul_pos (exp_pos _) (hMean_log_gap hx hx1), hd⟩

/-- At p = 2 the base is the square of the old one. -/
theorem hBase_two (hx : 0 < x) (η : ℝ) :
    hBase x (hMean x 2) (hMean x 2) η = (halfPlus x)^2 := by
  have hg := hMean_pos hx 2
  have he : hMean x 2 * hMean x 2 = halfPlus (x^2) := by
    unfold hMean
    rw [← rpow_add (by unfold halfPlus; positivity), show (1 : ℝ)/2 + 1/2 = 1 by norm_num,
      rpow_one, rpow_two]
  rw [hBase, div_self hg.ne', one_rpow, he]
  unfold halfPlus
  ring

private theorem hBase_deriv (hx : 0 < x) (η : ℝ) {d : ℝ}
    (hd : HasDerivAt (hMean x) d 2) :
    HasDerivAt (fun p : ℝ => hBase x (hMean x p) (hMean x (p/(p-1))) η)
      (-(x * d * η) / hMean x 2) 2 := by
  let q : ℝ → ℝ := fun p => p / (p - 1)
  have hq : q 2 = 2 := by unfold q; norm_num
  have hdq : HasDerivAt q (-1) 2 := by
    have hi := hasDerivAt_id' (2 : ℝ)
    convert hi.div (hi.sub_const 1) (by norm_num) using 1
    norm_num
  have hj : HasDerivAt (fun p => hMean x (q p)) (-d) 2 := by
    have hh : HasDerivAt (hMean x) d (q 2) := by rw [hq]; exact hd
    simpa [Function.comp_def] using hh.comp 2 hdq
  have hg := hMean_pos hx 2
  have hrat := hj.div hd hg.ne'
  have hr := hrat.rpow_const (p := η) (Or.inl (by rw [hq]; positivity))
  have hs := ((hd.mul hj).add (hr.const_mul x)).div_const 2
  convert hs using 1
  rw [hq, div_self hg.ne', one_rpow]
  field_simp
  ring

/-- If the prices differ, p = 2 cannot minimize the base on the open interval p > 1. -/
theorem hBase_improves (hx : 0 < x) (hx1 : x < 1) (he : η ≠ 0) :
    ∃ p : ℝ, 1 < p ∧
      hBase x (hMean x p) (hMean x (p/(p-1))) η < (halfPlus x)^2 := by
  obtain ⟨d,hdpos,hd⟩ := hMean_deriv_pos hx hx1
  by_contra h
  push_neg at h
  have hmin : IsLocalMin
      (fun p : ℝ => hBase x (hMean x p) (hMean x (p/(p-1))) η) 2 := by
    filter_upwards [lt_mem_nhds (show (1 : ℝ) < 2 by norm_num)] with p hp
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, hBase_two hx]
    exact h p hp
  have hz := hmin.hasDerivAt_eq_zero (hBase_deriv hx η hd)
  exact (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_pos hx hdpos).ne' he))
    (hMean_pos hx 2).ne') hz

/-- Conditional factorization after Hölder and the two restricted moment bounds.
No sign condition is needed on either shifted exponent. -/
theorem hWeight_factor {a : ℝ} (hx : 0 < x) (hg : 0 < g) (hj : 0 < j) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (L s ρ : ℝ) :
    x^(L * ((b+c)/(2*a)) * ρ) * g^(L * (s-b*ρ/a)) * j^(L * (s-c*ρ/a)) =
    (g*j)^(L*s) * (hWeight x g j b c)^(L * ((b+c)/(2*a)) * ρ) := by
  unfold hWeight
  apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hx, log_rpow hg, log_rpow hj, log_mul (by positivity) (by positivity),
    log_rpow (mul_pos hg hj), log_mul hg.ne' hj.ne', log_rpow (by positivity),
    log_div hx.ne' (by positivity), log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hg, log_rpow hj]
  have hbc := add_pos hb hc
  field_simp
  ring

/-- Strict comparison of the two moment bounds with e = Ls > 0. -/
theorem hBase_improves_rpow (hx : 0 < x) (hx1 : x < 1) (he : η ≠ 0)
    {e : ℝ} (hepos : 0 < e) :
    ∃ p : ℝ, 1 < p ∧
      (hBase x (hMean x p) (hMean x (p/(p-1))) η)^(e/2) < (halfPlus x)^e := by
  obtain ⟨p,hp,hm⟩ := hBase_improves hx hx1 he
  refine ⟨p,hp,?_⟩
  have hg := hMean_pos hx p
  have hj := hMean_pos hx (p/(p-1))
  have ht : 0 < halfPlus x := by unfold halfPlus; positivity
  have h := rpow_lt_rpow (hBase_pos hx hg hj η).le hm (show 0 < e/2 by positivity)
  rwa [← rpow_two, ← rpow_mul ht.le, show 2 * (e/2) = e by ring] at h

/-- Normalized version with a = L = 1, so that K = (b+c)/2. -/
theorem hWeight_factor_norm (hx : 0 < x) (hg : 0 < g) (hj : 0 < j) (hb : 0 < b)
    (hc : 0 < c) (s ρ : ℝ) :
    x^(((b+c)/2) * ρ) * g^(s-b*ρ) * j^(s-c*ρ) =
    (g*j)^s * (hWeight x g j b c)^(((b+c)/2) * ρ) := by
  simpa using hWeight_factor hx hg hj (a := 1) zero_lt_one hb hc 1 s ρ

end
end ThreeSlices
