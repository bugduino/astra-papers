import Joint

/-! The two-projection induction with the zero-pivot correction. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
variable {T : U →ₗ[F] V →ₗ[F] W} {X : Submodule F V} {Z : Submodule F W}
variable [Fintype F] [Fintype U] [FiniteDimensional F U] [FiniteDimensional F V]
  [FiniteDimensional F W] {B C s : ℝ}

set_option maxHeartbeats 1300000 in
theorem moment {X : Submodule F V} {Z : Submodule F W} {s : ℝ} (hb : 0 < B) (hc : 0 < C) (f : Floor T X Z (bits F) B C s)
    (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    gen T X Z ((B+C)/2) x ≤ hh x ^ s := by
  let K := (B+C)/2
  have hk : 0 < K := by unfold K; positivity
  change gen T X Z K x ≤ _
  rcases hx.eq_or_lt with e|hx
  · subst x
    have e : gen T X Z K 0 = zeroMass T X Z := by
      unfold gen weight zeroMass
      congr 1
      funext a
      split_ifs with h
      · simp [h]
      · exact Real.zero_rpow (mul_ne_zero hk.ne' (Nat.cast_ne_zero.mpr h))
    rw [e]
    exact f.zero 0 le_rfl zero_le_one
  apply squeeze_moment (gen T X Z K) s _ (zeroMass_nn T X Z) _ _ f.zero _ x hx hx1
  · intro y hy hy1
    rw [← av_const (I:=U) 1]
    apply av_le
    intro i
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hy hy1
      (show 0 ≤ K*hit (T i) X Z by positivity)
  · unfold gen weight; simp [av_const]
  intro z hz hz1
  let t := hh (z^2)
  let w := weight T X Z K (z/t)
  let e := gen T X Z K (z^2) - t^s
  let indi := fun a => if hit (T a) X Z = 0 then (1:ℝ) else 0
  have step (a : U) : joint T X Z K z a ≤ t^s * w a + e*indi a := by
    by_cases h : hit (T a) X Z = 0
    · have h' : w a = 1 := by simp [w, weight,h]
      rw [h',show indi a = 1 from if_pos h,mul_one,mul_one]
      unfold e
      rw [add_sub_cancel]
      exact joint_zero hz a
    rw [show indi a = 0 from if_neg h,mul_zero,add_zero]
    have h₁ := hit_add (T a) X Z
    have h₂ := hit_eq (T a) X Z
    have h₃ := (Z ⊔ X.map (T a) : Submodule F W).finrank_le
    have hz2 : z ^ 2 ≤ 1 := by nlinarith
    have hl := moment hb hc (f.left a) (z^2) (sq_nonneg _) hz2
    have hr := moment hb hc (f.right a) (z^2) (sq_nonneg _) hz2
    exact (av_le (weight_le (T:=T) (X:=X) (Z:=Z) hz hz1 hk.le a)).trans
      (proj_two hz (show 2*K = B+C by unfold K; ring) a hl hr)
  have i := av_le step
  rw [av_add,av_mul,av_mul] at i
  unfold gen
  rw [← av_product]
  change _ ≤ t^s * av w + av indi * e
  rw [mul_comm (av indi)]
  exact i
termination_by finrank F X + (finrank F W - finrank F Z)
decreasing_by all_goals omega

end
end ThreeSlices
