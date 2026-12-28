import Price

/-! Theorems 2.1 and 1.1 at the actual minimum over decompositions, in the
    paper's units. Positive prices need not be rational. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
variable {T : U →ₗ[F] V →ₗ[F] W} {X : Submodule F V} {Z : Submodule F W}
variable [Fintype F] [Fintype U] [FiniteDimensional F U] [FiniteDimensional F V]
  [FiniteDimensional F W] {a b c s x : ℝ}

def momentAt (T : U →ₗ[F] V →ₗ[F] W) (a b c x : ℝ) :=
  av fun u => x ^ (bits F * ((b+c)/(2*a)) * rk (T u))

omit [FiniteDimensional F U] [FiniteDimensional F W] in
theorem momentAt_eq (T : U →ₗ[F] V →ₗ[F] W) (a b c x : ℝ) :
    momentAt T a b c x = gen T ⊤ ⊥ ((bits F*b/a+bits F*c/a)/2) x := by
  unfold gen weight momentAt
  simp_rw [hit_full]
  rw [show bits F * ((b+c)/(2*a)) = (bits F*b/a+bits F*c/a)/2 by
        simp only [div_eq_mul_inv,mul_inv]; ring]

theorem weighted_moment (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (o : Optimal T a b c s)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    momentAt T a b c x ≤ hh x ^ (bits F*(s/a)) := by
  rw [momentAt_eq]
  have := bits_pos F
  exact moment (by positivity) (by positivity) (o.scaled ha) x hx hx1

theorem weighted_strict (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (o : Optimal T a b c s)
    (hx : 0 < x) (hx1 : x < 1) (ht : T ≠ 0) (h : 2 < Fintype.card F ∨ b ≠ c) :
    momentAt T a b c x < hh x ^ (bits F*(s/a)) := by
  rw [momentAt_eq]
  have hp := bits_pos F
  have hb' : 0 < bits F*b/a := by positivity
  have hc' : 0 < bits F*c/a := by positivity
  rcases h with h|h
  · exact moment_strict hb' hc' (o.scaled ha) hx hx1 h ht
  have hs := o.positive ha hb hc ht
  exact holder_strict (moment_rule T hb' hc') hb' hc' (o.scaled ha) (by positivity)
    (fun e => h (mul_left_cancel₀ hp.ne' ((div_left_inj' ha.ne').mp e))) x hx hx1

theorem unequal_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (o : Optimal T a b c s)
    (hx : 0 < x) (hx1 : x < 1) {p : ℝ} (hp : 1 < p) :
    momentAt T a b c x ≤
      hBase x (hMean x p) (hMean x (p/(p-1))) ((b-c)/(b+c)) ^ (bits F*(s/a)/2) := by
  rw [momentAt_eq]
  have h := bits_pos F
  have hb' : 0 < bits F*b/a := by positivity
  have hc' : 0 < bits F*c/a := by positivity
  have hη : (b-c)/(b+c) = (bits F*b/a-bits F*c/a) / (bits F*b/a+bits F*c/a) := by
    field_simp
    ring
  rw [hη]
  exact holder_bound (moment_rule T hb' hc') hb' hc' (o.scaled ha) x hx hx1 p hp

def testPoint (a b c : ℝ) := (2:ℝ)^(-(2*a/(b+c)))
theorem test_mem (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < testPoint a b c ∧ testPoint a b c < 1 := by
  unfold testPoint
  exact ⟨by positivity, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    exact neg_neg_of_pos (by positivity))⟩

variable [Fintype V]
omit [FiniteDimensional F U] [FiniteDimensional F W] in
theorem test_value (T : U →ₗ[F] V →ₗ[F] W) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    momentAt T a b c (testPoint a b c) = mass T / (Fintype.card U * (Fintype.card V:ℝ)) := by
  have hx := (test_mem ha hb hc).1
  have hw (u : U) : testPoint a b c ^ (bits F * ((b+c)/(2*a)) * rk (T u)) =
      vol (T u) / Fintype.card V := by
    have e : -(2*a/(b+c)) * (bits F * ((b+c)/(2*a))) = - bits F := by field_simp; ring
    rw [Real.rpow_mul_natCast hx.le, testPoint, ← Real.rpow_mul (by norm_num),e,
      Real.rpow_neg (by norm_num), bits_pow (F:=F) (by positivity), inv_pow,
      eq_div_iff (by positivity),← cardinal (T u),mul_comm (vol _)]
    exact inv_mul_cancel_left₀ (by positivity) _
  unfold momentAt av
  simp_rw [hw]
  rw [← sum_div,div_div, mass,mul_comm (Fintype.card V:ℝ)]

def priceDen (a b c : ℝ) := 1 - Real.log (1 + testPoint a b c) / Real.log 2

theorem priceDen_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < priceDen a b c := by
  obtain ⟨hl,hu⟩ := test_mem ha hb hc
  exact sub_pos.mpr ((div_lt_one (Real.log_pos (by norm_num))).mpr
    (Real.log_lt_log (by positivity) (by linarith)))

omit [FiniteDimensional F U] [FiniteDimensional F W] [FiniteDimensional F V] in
theorem log_conversion (T : U →ₗ[F] V →ₗ[F] W) (ha : 0 < a) (b c s : ℝ) :
    Real.log (hh (testPoint a b c) ^ (bits F*(s/a))) -
      Real.log (mass T / (Fintype.card U * (Fintype.card V:ℝ))) =
    Real.log (Fintype.card F) / a * (a*arank T - s*priceDen a b c) := by
  have ht : 0 < testPoint a b c := by unfold testPoint; positivity
  have hq : 0 < Real.log (Fintype.card F) := Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hm := mass_pos T
  rw [Real.log_rpow (hh_pos ht.le), ← inv_div _ (mass T),Real.log_inv, hh,
      Real.log_div (by positivity) (by norm_num), bits, priceDen, arank]
  field_simp
  ring

theorem price_bound (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (o : Optimal T a b c s) :
    s ≤ a*arank T / priceDen a b c ∧
    (T ≠ 0 → 2 < Fintype.card F ∨ b ≠ c → s < a*arank T / priceDen a b c) := by
  obtain ⟨hl,hu⟩ := test_mem ha hb hc
  have ip := test_value T ha hb hc
  have hpos : 0 < momentAt T a b c (testPoint a b c) := by
    rw [ip]
    have := mass_pos T
    positivity
  have hq : 0 < Real.log (Fintype.card F) / a :=
    div_pos (Real.log_pos (by exact_mod_cast Fintype.one_lt_card)) ha
  have e := log_conversion T ha b c s
  rw [← ip] at e
  constructor
  · have h := sub_nonneg.mpr (Real.log_le_log hpos (weighted_moment ha hb hc o hl.le hu.le))
    rw [e] at h
    exact (le_div_iff₀ (priceDen_pos ha hb hc)).mpr
      (sub_nonneg.mp (nonneg_of_mul_nonneg_right h hq))
  · intro ht h
    have H := sub_pos.mpr (Real.log_lt_log hpos (weighted_strict ha hb hc o hl hu ht h))
    rw [e] at H
    exact (lt_div_iff₀ (priceDen_pos ha hb hc)).mpr
      (sub_pos.mp (pos_of_mul_pos_right H hq.le))

theorem uniform_den : priceDen 1 1 1 = Real.log (4/3) / Real.log 2 := by
  have two := Real.log_pos (by norm_num : (1:ℝ)<2)
  have e : testPoint 1 1 1 = 1/2 := by
    norm_num [testPoint,show -(2*(1:ℝ)/(1+1)) = -1 by norm_num,Real.rpow_neg_one]
  rw [priceDen,e, show (4:ℝ)/3 = 2/(1+1/2) by norm_num,Real.log_div (by norm_num) (by norm_num)]
  field_simp

/-- An optimal decomposition for both notions of slice, with the strict
    all-field bound and an explicit comparison to every ordinary sum. -/
theorem sharp_uniform (T : U →ₗ[F] V →ₗ[F] W) :
    ∃ m n k, Admissible T m n k ∧
      (∀ i j l, Slices T i j l → m+n+k ≤ i+j+l) ∧
      (↑(m+n+k) : ℝ) ≤ arank T / (Real.log (4/3)/Real.log 2) ∧
      (2 < Fintype.card F → T ≠ 0 →
        (↑(m+n+k) : ℝ) < arank T / (Real.log (4/3)/Real.log 2)) := by
  obtain ⟨s,o⟩ := optimal_exists T (a:=1) (b:=1) (c:=1) zero_le_one zero_le_one zero_le_one
  obtain ⟨m,n,k,h,rfl⟩ := o.1
  obtain ⟨ub,hu⟩ := price_bound one_pos one_pos one_pos o
  simp only [one_mul,uniform_den] at ub hu
  refine ⟨m,n,k,h,?_,?_,?_⟩
  · intro i j l he
    have H := o.2 _ _ _ he
    simp only [one_mul] at H
    exact_mod_cast H
  · simpa only [Nat.cast_add] using ub
  · intro hq ht
    simpa only [Nat.cast_add] using hu ht (Or.inl hq)

end
end ThreeSlices
