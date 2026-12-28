import Joint
import HolderStep

/-!
# Hölder's inequality in the weighted moment argument

The normalized prices are B = Lb/a, C = Lc/a, where L = log₂ q. The floor
s is in the same units, hence the final exponent here is s/2. All uses of
the moment bound refer to the same map T and prices B and C.
-/

namespace ThreeSlices
noncomputable section

variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
  [Fintype F] [Fintype U]

/-- The moment theorem for all restrictions of the given map at fixed prices. -/
def MomentRule (T : U →ₗ[F] V →ₗ[F] W) (B C : ℝ) : Prop :=
  ∀ (X : Submodule F V) (Z : Submodule F W) (s : ℝ), Floor T X Z (bits F) B C s →
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → gen T X Z ((B+C)/2) x ≤ hh x ^ s

variable {T : U →ₗ[F] V →ₗ[F] W} {X : Submodule F V} {Z : Submodule F W}
  {B C s x p q : ℝ}

/-- The two projected moments may have negative price floors. -/
private theorem MomentRule.power (rule : MomentRule T B C)
    (f : Floor T X Z (bits F) B C s) (hx : 0 < x) (hx1 : x ≤ 1) (hp : 0 < p) :
    gen T X Z ((B+C)/2) (x^p) ≤ ((hMean x p)^s)^p := by
  have hp0 := Real.rpow_pos_of_pos hx p
  have h := rule X Z s f (x^p) hp0.le (Real.rpow_le_one hx.le hx1 hp.le)
  rw [← Real.rpow_mul (hMean_pos hx p).le, hMean]
  change gen T X Z ((B+C)/2) (x^p) ≤ ((hh (x^p)) ^ (1 / p)) ^ (s*p)
  rwa [← Real.rpow_mul (hh_pos hp0.le).le, show 1/p * (s*p) = s by field_simp]

variable [FiniteDimensional F V] [FiniteDimensional F W]

/-- Conditional bound at each pivot a, including pivots of rank zero. -/
private theorem holder_joint (rule : MomentRule T B C) (hb : 0 < B) (hc : 0 < C)
    (f : Floor T X Z (bits F) B C s) (hx : 0 < x) (hx1 : x ≤ 1)
    (hpq : p.HolderConjugate q) (a : U) :
    joint T X Z ((B+C)/2) x a ≤ (hMean x p * hMean x q)^s *
      weight T X Z ((B+C)/2) (hWeight x (hMean x p) (hMean x q) B C) a := by
  have hg := hMean_pos hx p
  have hj := hMean_pos hx q
  have hL := rule.power (f.left a) hx hx1 hpq.pos
  have hR := rule.power (f.right a) hx hx1 hpq.symm.pos
  have h := proj_bound hx hpq (Real.rpow_pos_of_pos hg _) (Real.rpow_pos_of_pos hj _) a hL hR
  have ha : joint T X Z ((B+C)/2) x a ≤ av (proj T X Z ((B+C)/2) x a) :=
    av_le fun u => weight_le hx hx1 (by positivity) a u
  apply (ha.trans h).trans_eq
  rw [← mul_assoc]
  exact hWeight_factor_norm hx hg hj hb hc s (hit (T a) X Z)

/-- Proposition 3.1, with p on the restricted input and p/(p-1) on the quotient. -/
theorem holder_bound (rule : MomentRule T B C) (hb : 0 < B) (hc : 0 < C)
    (f : Floor T X Z (bits F) B C s) (x : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (p : ℝ) (hp : 1 < p) :
    gen T X Z ((B+C)/2) x ≤
      (hBase x (hMean x p) (hMean x (p/(p-1))) ((B-C)/(B+C)))^(s/2) := by
  let q := p/(p-1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  let g := hMean x p
  let j := hMean x q
  let w := hWeight x g j B C
  have hg : 0 < g := hMean_pos hx p
  have hj : 0 < j := hMean_pos hx q
  have hbase := hBase_pos hx hg hj ((B-C)/(B+C))
  obtain ⟨hw,hw1⟩ := hWeight_bounds hx hpq.pos hpq.symm.pos hb hc
  have h := av_le (holder_joint rule hb hc f hx hx1.le hpq)
  rw [av_mul] at h
  have he : av (joint T X Z ((B+C)/2) x) = gen T X Z ((B+C)/2) x ^ 2 :=
    av_product (weight T X Z ((B+C)/2) x)
  rw [he] at h
  have hs : gen T X Z ((B+C)/2) x ^ 2 ≤ (g*j)^s * (hh w)^s :=
    h.trans (mul_le_mul_of_nonneg_left (rule X Z s f w hw.le hw1)
      (Real.rpow_pos_of_pos (mul_pos hg hj) _).le)
  rw [← Real.mul_rpow (mul_pos hg hj).le (hh_pos hw.le).le] at hs
  change _ ≤ (g*j * halfPlus w)^s at hs
  rw [hBase_eq hx hg hj hb hc] at hs
  have hr := Real.le_sqrt_of_sq_le hs
  rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul hbase.le, show s * (1/2) = s/2 by ring] at hr

/-- Unequal prices make the original moment bound strict at every interior point. -/
theorem holder_strict (rule : MomentRule T B C) (hb : 0 < B) (hc : 0 < C)
    (f : Floor T X Z (bits F) B C s) (hs : 0 < s) (hne : B ≠ C)
    (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    gen T X Z ((B+C)/2) x < hh x ^ s := by
  have he : (B-C)/(B+C) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (add_pos hb hc).ne'
  obtain ⟨p,hp,hi⟩ := hBase_improves_rpow hx hx1 he hs
  exact (holder_bound rule hb hc f x hx hx1 p hp).trans_lt hi

end
end ThreeSlices
