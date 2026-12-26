import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace WeightedSAT
noncomputable section
open Finset Module



open scoped Classical



theorem meter (γ : ℝ) (h0 : 0 ≤ γ) :
    Real.exp (γ/2) * (1-γ*(1-Real.exp (-1))) ≤ 1 := by
  have ha := Real.add_one_le_exp (1:ℝ)
  have hb : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc := Real.add_one_le_exp (-(γ/2))
  have hs : 1-γ*(1-Real.exp (-1)) ≤ Real.exp (-(γ/2)) := by
    nlinarith
  apply (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem tail_repair {η D P H : ℝ} (he : 0 ≤ η) (hD : H/8 ≤ D)
    (hP : P < η*H/32) : η*H/32 < η*D/2 - P := by
  nlinarith [mul_le_mul_of_nonneg_left hD he]

theorem survival_supermartingale {p : ℝ} :
    (1-p)*Real.exp p ≤ 1 := by
  have hc := Real.add_one_le_exp (-p)
  have he : 1-p ≤ Real.exp (-p) := by linarith
  apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem representative_charge (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    1-b/a ≤ Real.log (a/b) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne']
  rw [Real.log_div hb.ne' ha.ne'] at h
  linarith

theorem scan_low (U g H J h R : ℝ)
    (hH : 0 ≤ H) (hJ : J ≤ H/48) (hh : H≤J+2*(1+U/g)*J+H/8+h*U/R+H/4) :
    H/2 ≤ U*(2*J/g+h/R) := by
  have h' : U*(2*J/g+h/R) = 2*(U/g)*J+h*U/R := by ring
  rw [h']
  linarith

theorem sparse_numerics (T R q g L : ℝ)
    (hq : 0 < q) (hT : R*T ≤ 192*q) (hg : g*L≤q/2^14)
    (ho : 20*(R+1)*L+T≤q/16) :
    20*(g+R+1)*L+T+R*T*(24/2^20)<q/4 := by
  linarith

theorem endpoint (θ : ℝ) :
    (1-3*θ)+3*(1-(1-3*θ))/(9/4)=1+θ ∧
    (1-3*θ)+2*(1-(1-3*θ))/(9/4)=1-θ/3 := by
  constructor <;> ring
theorem sparse_reconstruction (W U Z A B : ZMod 2)
    (hcur : U = W + A+B) (hprev : B = A + Z) :
    W=U-Z := by
  rw [hcur,hprev]
  have h : A+A=0 := by
    rw [← two_mul, show (2:ZMod 2) = 0 from by decide,zero_mul]
  rw [← add_assoc,add_sub_cancel_right,add_assoc W A A,h,add_zero]

theorem risky_window (c R h ε : ℝ)
    (hR : 0<R) (he : 0<ε)
    (hbudget : c*(R*ε) ≤ 4*R*(ε*h/16)) :
    c ≤ h/4 := by
  by_contra! hcon
  have hh := mul_lt_mul_of_pos_right hcon (mul_pos hR he)
  nlinarith

theorem folded {ι : Type} (S : Finset ι) (D : ι → ℕ) (u w : ℕ)
    (hu : 0 < u) (hw : 2*w ≤ u)
    (h : 8*(u-w+1)*(∑ i ∈ S, D i) ≤ w*S.card*u) :
    4*(∑ i ∈ S, D i) ≤ S.card*w := by
  apply le_of_mul_le_mul_right _ hu
  have hb : 4*u ≤ 8*(u-w+1) := by omega
  calc
    _ = 4*u*(∑ i ∈ S, D i) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hb
    _ ≤ _ := h
    _ = _ := by ring

theorem activeReport {R : Type} [CommRing R] (a b x y : R)
    (h1 : a*a=a) (h2 : a*b=0) :
    a*(a*x+b*y)=a*x := by rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2, zero_mul, add_zero]

theorem data_freedom {K V W : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) :
    finrank K V - finrank K W ≤
    finrank K (LinearMap.ker f) := by
  have hr := f.finrank_range_add_finrank_ker
  have hl := (LinearMap.range f).finrank_le
  omega

theorem clock_cost {ι : Type} (s : Finset ι) (V : ι → ℝ)
    (u K : ℝ) (hu : ∑ i ∈ s, V i ≤ u)
    (hK : 0<K) (hv : ∀ i ∈ s, K ≤ V i) :
    (s.card : ℝ) ≤ u/K := by
  apply (le_div_iff₀ hK).mpr
  have h := Finset.sum_le_sum hv
  simpa only [Finset.sum_const, nsmul_eq_mul] using h.trans hu

theorem signs_of_large (u x y : ℝ) (hu : |x| < |u|) (hv : |y| < |u|) :
    (0 < u+x ∧ 0 < u+y) ∨ (u+x < 0 ∧ u+y < 0) := by
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h] at hu hv
    have hu' := abs_lt.mp hu
    have hv' := abs_lt.mp hv
    exact Or.inl ⟨by linarith [hu'.1],by linarith [hv'.1]⟩
  rw [abs_of_nonpos h] at hu hv
  have hu' := abs_lt.mp hu
  have hv' := abs_lt.mp hv
  exact Or.inr ⟨by linarith [hu'.2],by linarith [hv'.2]⟩

theorem offset_layer (A u a b d : ℝ)
    (hA : 1<A) (hu : 0<u)
    (hd : |d| ≤ A*u) (hb : |b| ≤ A*u)
    (alt : a=d ∨ A^2*u < |a|) :
    a-d=0 ∨ (0 < a-d ∧ 0 < a+b) ∨ (a-d<0 ∧ a+b<0) := by
  rcases alt with he|hl
  · exact Or.inl (sub_eq_zero.mpr he)
  have hc : A*u < |a| := lt_trans (by
    apply mul_lt_mul_of_pos_right _ hu
    nlinarith) hl
  right
  simp only [sub_eq_add_neg]
  exact signs_of_large a (-d) b (by simpa using hd.trans_lt hc) (hb.trans_lt hc)

theorem tie_reading (b u x : ℝ) (h : b≠0 → |x| < |u|)
    (he : u+x=0) : b=0 := by
  by_contra hb
  have hu : u = -x := by linarith
  have := h hb
  rw [hu,abs_neg] at this
  exact lt_irrefl _ this

theorem mask_count {w d h f : ℕ} (h1 : h ≤ d) (h2 : w ≤ 2*f) (h3 : f ≤ w) :
    2*(f*h+(w-f)*d)+(d-h)*w ≤ 2*(w*d) := by
  have hw : w*d = f*d + (w-f)*d := by
    rw [← add_mul, Nat.add_sub_of_le h3]
  have hm := Nat.mul_le_mul_right (d-h) h2
  rw [Nat.mul_comm w (d-h), Nat.mul_sub, Nat.mul_assoc,Nat.mul_assoc] at hm
  have hle := Nat.mul_le_mul_left (2*f) h1
  simp only [Nat.mul_assoc] at hle
  omega

theorem independence_step (A U H v : ℝ) (hspan : v ≤ A*H) (hA : 0<A) (hH : H ≤ U/A) :
    v ≤ U := hspan.trans (by rw [mul_comm]; exact (le_div_iff₀ hA).mp hH)

theorem earlier_small (A U v : ℝ) (hA : 0<A) (hv : v ≤ A^2*U) :
    v ≤ A^3*U/A := by
  rw [le_div_iff₀ hA]
  calc
    v*A ≤ (A^2*U)*A := mul_le_mul_of_nonneg_right hv hA.le
    _ = _ := by ring

/-- Finite adaptive experiments. An unmarked split reveals arbitrary extra
information. At a marked split the success probability is at least η.
The indices are accumulated opportunities D, successes P, and the final
bad-event probability conditional on the current history. -/
inductive BadProb (η H : ℝ) : ℝ → ℝ → ℝ → Prop where
  | hit {D P : ℝ} (hd : H/8 ≤ D) (hp : P < η*H/32) : BadProb η H D P 1
  | miss {D P : ℝ} (h : ¬ (H/8 ≤ D ∧ P < η*H/32)) : BadProb η H D P 0
  | mix {D P p a b : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1)
      (left : BadProb η H D P a) (right : BadProb η H D P b) :
      BadProb η H D P (p*a+(1-p)*b)
  | mark {D P p a b : ℝ} (hp : η ≤ p) (hu : p ≤ 1)
      (yes : BadProb η H (D+1) (P+1) a) (no : BadProb η H (D+1) P b) :
      BadProb η H D P (p*a+(1-p)*b)

theorem adaptive_bound {η H D P z : ℝ} (hη : 0 ≤ η) (h : BadProb η H D P z) :
    z ≤ Real.exp (η*D/2-P-η*H/32) := by
  induction h with
  | hit hd hp =>
    exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr (tail_repair hη hd hp).le)
  | miss _ => exact (Real.exp_pos _).le
  | @mix D P p a b hp hu _ _ ih₁ ih₂ =>
    exact (add_le_add (mul_le_mul_of_nonneg_left ih₁ hp)
      (mul_le_mul_of_nonneg_left ih₂ (sub_nonneg.mpr hu))).trans (by apply le_of_eq; ring)
  | @mark D P p a b hp hu _ _ ih₁ ih₂ =>
    refine (add_le_add (mul_le_mul_of_nonneg_left ih₁ (hη.trans hp))
      (mul_le_mul_of_nonneg_left ih₂ (sub_nonneg.mpr hu))).trans ?_
    have he : Real.exp (η/2) * (1-p*(1-Real.exp (-1))) ≤ 1 := by
      apply le_trans _ (meter η hη)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hh)) _
    set t := η*D/2-P-η*H/32
    rw [show η*(D+1)/2-(P+1)-η*H/32 = t+η/2+(-1) by dsimp [t]; ring,
        show η*(D+1)/2-P-η*H/32 = t+η/2 by dsimp [t]; ring,
        Real.exp_add, Real.exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos t).le]

theorem adaptive_tail {η H z : ℝ} (hη : 0 ≤ η) (h : BadProb η H 0 0 z) :
    z ≤ Real.exp (-(η*H/32)) := by
  simpa using adaptive_bound hη h

end
end WeightedSAT
#print axioms WeightedSAT.meter
#print axioms WeightedSAT.tail_repair
#print axioms WeightedSAT.survival_supermartingale
#print axioms WeightedSAT.representative_charge
#print axioms WeightedSAT.scan_low
#print axioms WeightedSAT.sparse_numerics
#print axioms WeightedSAT.endpoint
#print axioms WeightedSAT.sparse_reconstruction
#print axioms WeightedSAT.risky_window
#print axioms WeightedSAT.folded
#print axioms WeightedSAT.activeReport
#print axioms WeightedSAT.data_freedom
#print axioms WeightedSAT.clock_cost
#print axioms WeightedSAT.signs_of_large
#print axioms WeightedSAT.offset_layer
#print axioms WeightedSAT.tie_reading
#print axioms WeightedSAT.mask_count
#print axioms WeightedSAT.independence_step
#print axioms WeightedSAT.earlier_small
#print axioms WeightedSAT.adaptive_bound
#print axioms WeightedSAT.adaptive_tail
