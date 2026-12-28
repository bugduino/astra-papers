import Geometry

/-! Average over a translate and its two projections. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
variable {T : U →ₗ[F] V →ₗ[F] W} {X : Submodule F V} {Z : Submodule F W}
variable [Fintype U] {x p q K g j s B C : ℝ}

def weight (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W)
    (K x : ℝ) (u : U) : ℝ := x ^ (K * hit (T u) X Z)
def gen (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W)
    (K x : ℝ) := av (weight T X Z K x)
def joint (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W)
    (K x : ℝ) (a : U) := av fun u => weight T X Z K x u * weight T X Z K x (u+a)
def proj (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W)
    (K x : ℝ) (a u : U) :=
  weight T X Z K x a * (weight T (X ⊓ Z.comap (T a)) Z K x (u+a) *
    weight T X (Z ⊔ X.map (T a)) K x u)

omit [Fintype U] in
theorem weight_pow (hx : 0 ≤ x) (p K : ℝ) (u : U) :
    (weight T X Z K x u)^p = weight T X Z K (x^p) u := by
  rw [weight,weight,← Real.rpow_mul hx,← Real.rpow_mul hx,mul_comm _ p]

omit [Fintype U] in
theorem weight_le [FiniteDimensional F V] (hx : 0 < x) (hx1 : x ≤ 1) (hK : 0 ≤ K) (a u : U) :
    weight T X Z K x u * weight T X Z K x (u+a) ≤ proj T X Z K x a u := by
  unfold proj weight
  rw [map_add,← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx]
  apply Real.rpow_le_rpow_of_exponent_ge hx hx1
  simp only [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hK
  rw [add_comm (hit (T u + T a) _ _ : ℝ),← add_assoc]
  exact_mod_cast overlap (T a) (T u) X Z

theorem proj_bound (hx : 0 < x) (hpq : p.HolderConjugate q)
    (hg : 0 < g) (hj : 0 < j) (a : U)
    (hL : gen T (X ⊓ Z.comap (T a)) Z K (x^p) ≤ g ^ p)
    (hR : gen T X (Z ⊔ X.map (T a)) K (x^q) ≤ j ^ q) :
    av (proj T X Z K x a) ≤ weight T X Z K x a * (g*j) := by
  unfold proj
  rw [av_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hx _).le
  apply av_holder (f:=fun i => weight T (X ⊓ Z.comap (T a)) Z K x (i+a)) (g:=weight T X (Z ⊔ X.map (T a)) K x) hpq (fun _ => (Real.rpow_pos_of_pos hx _).le) (fun _ =>
    (Real.rpow_pos_of_pos hx _).le) hg hj
  · simp_rw [weight_pow hx.le]
    rw [av_shift (weight T (X ⊓ Z.comap (T a)) Z K (x^p))]
    exact hL
  · simp_rw [weight_pow hx.le]
    exact hR

theorem proj_two (hx : 0 < x) (hK : 2*K = B+C) (a : U)
    (hl : gen T (X ⊓ Z.comap (T a)) Z K (x^2) ≤ hh (x^2) ^ (s-B*hit (T a) X Z))
    (hr : gen T X (Z ⊔ X.map (T a)) K (x^2) ≤ hh (x^2) ^ (s-C*hit (T a) X Z)) :
    av (proj T X Z K x a) ≤ hh (x^2)^s * weight T X Z K (x/hh (x^2)) a := by
  let t := hh (x^2)
  have ht : 0 < t := hh_pos (by positivity)
  have aux (r : ℝ) : (t ^ (r/2)) ^ (2:ℝ) = t^r := by
    rw [← Real.rpow_mul ht.le,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have fac : ∀ (r : ℝ), x^(K*r)*(t^((s-B*r)/2)*t^((s-C*r)/2)) =
      t^s * (x/t)^(K*r) := by
    intro r
    rw [Real.div_rpow hx.le ht.le,← Real.rpow_add ht,
      show (s-B*r)/2+(s-C*r)/2 = s-K*r by linarith only [congrArg (· * r) hK],
      Real.rpow_sub ht]
    ring
  unfold weight
  change _ ≤ t^s * (x/t)^(K*↑(hit (T a) X Z))
  rw [← fac]
  apply proj_bound hx Real.HolderConjugate.two_two (by positivity) (by positivity) a
  · rw [aux,Real.rpow_two]; exact hl
  · rw [aux,Real.rpow_two]; exact hr

theorem joint_zero (hx : 0 < x) (a : U) :
    joint T X Z K x a ≤ gen T X Z K (x^2) := by
  let f := weight T X Z K x
  have h := av_le (fun u => show f u*f (u+a) ≤ (f u ^ 2 + f (u+a) ^ 2)/2 by
    nlinarith [sq_nonneg (f u - f (u+a))])
  rw [av_div,av_add, av_shift (fun i => f i ^ 2), add_self_div_two] at h
  have e (i : U) : f i ^ 2 = weight T X Z K (x^2) i := by
    simpa only [Real.rpow_two] using weight_pow (T:=T) (X:=X) (Z:=Z) hx.le 2 K i
  simp_rw [e] at h
  exact h
end
end ThreeSlices
