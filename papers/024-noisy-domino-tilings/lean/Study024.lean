import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace Study024

/-! Finite probability inequalities. We use unbundled mass functions. -/
variable {Ω I X Y : Type} [Fintype Ω] [Fintype I] [Fintype X] [Fintype Y]

def affinity (p q : Ω → ℝ) : ℝ := ∑ x, √(p x) * √(q x)

def marginal [DecidableEq X] (π : Ω → X) (p : Ω → ℝ) (x : X) : ℝ :=
  ∑ z ∈ univ.filter (fun z => π z = x), p z

theorem project [DecidableEq X] (π : Ω → X) {p q : Ω → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    affinity p q ≤ affinity (marginal π p) (marginal π q) := by
  unfold affinity
  rw [← sum_fiberwise univ π (fun z => √(p z) * √(q z))]
  exact sum_le_sum fun _ _ => Real.sum_sqrt_mul_sqrt_le _ hp hq

theorem overlap {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
    1 - (∑ i, |p i - q i|) / 2 ≤ affinity p q := by
  have H : ∑ i, (p i + q i - |p i - q i|) ≤ 2 * affinity p q := by
    unfold affinity
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith [Real.sq_sqrt (hp i), Real.sqrt_le_sqrt h, Real.sqrt_nonneg (p i)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith [Real.sq_sqrt (hq i), Real.sqrt_le_sqrt h, Real.sqrt_nonneg (q i)]
  rw [sum_sub_distrib, sum_add_distrib, sp, sq] at H
  linarith

theorem sqrt_sum (f : I → ℝ) (h : ∀ i, 0 ≤ f i) :
    √(∑ i, f i) ≤ ∑ i, √(f i) := by
  refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ => Real.sqrt_nonneg _, ?_⟩
  rw [sq, sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hi' : √(f i) ≤ ∑ j, √(f j) :=
    single_le_sum (f := fun j => √(f j)) (fun _ _ => Real.sqrt_nonneg _) hi
  exact (Real.mul_self_sqrt (h i)).symm.le.trans
    (mul_le_mul_of_nonneg_left hi' (Real.sqrt_nonneg _))

/-- Each component can be tested using its own projection. -/
theorem mixture {p : Ω → ℝ} {a : I → ℝ} {q : I → Ω → ℝ}
    (ha : ∀ i, 0 ≤ a i) (sa : ∑ i, a i = 1) (hq : ∀ i z, 0 ≤ q i z)
    {r : ℝ} (hr : 0 ≤ r) (hc : ∀ i, affinity p (q i) ≤ r) :
    affinity p (fun z => ∑ i, a i * q i z) ≤ √(Fintype.card I : ℝ) * r := by
  have w := Real.sum_sqrt_mul_sqrt_le (f := a) (g := fun _ => 1) univ ha (fun _ => zero_le_one)
  simp [sa] at w
  unfold affinity
  calc
    _ ≤ ∑ z, √(p z) * ∑ i, √(a i * q i z) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (sqrt_sum _ fun i => mul_nonneg (ha i) (hq i z)) (Real.sqrt_nonneg _)
    _ = ∑ i, √(a i) * affinity p (q i) := by
      simp only [affinity, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro z _
      rw [Real.sqrt_mul (ha i)]
      ring
    _ ≤ ∑ i, √(a i) * r := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hc i) (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right w hr


/-- For a partition into pattern classes, `a i` and `b i` are the two
complementary incidence probabilities, possibly subnormalized. -/
theorem clean {p q : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    [DecidableEq I] (π : Ω → I) {a b : I → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i ≤ 1) (sb : ∑ i, b i ≤ 1)
    (h : ∀ i, marginal π p i * marginal π q i ≤ r * (a i * b i)) :
    affinity p q ≤ √r := by
  refine (project π hp hq).trans ?_
  calc
    _ ≤ √r * ∑ i, √(a i) * √(b i) := by
      unfold affinity
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      have hpi : 0 ≤ marginal π p i := sum_nonneg fun j _ => hp j
      rw [← Real.sqrt_mul hpi, ← Real.sqrt_mul (ha i), ← Real.sqrt_mul hr]
      exact Real.sqrt_le_sqrt (h i)
    _ ≤ _ := by
      apply mul_le_of_le_one_right (Real.sqrt_nonneg _)
      refine (Real.sum_sqrt_mul_sqrt_le univ ha hb).trans ?_
      simpa using mul_le_mul (Real.sqrt_le_sqrt sa) (Real.sqrt_le_sqrt sb)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Entries of M are square roots of joint probabilities. -/
def swap (M : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ z, ∑ y, ∑ w, (M x y * M z w) * (M x w * M z y)

theorem swap_bound (M : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ)
    (hu : ∑ x, u x ^ 2 = 1) (hv : ∑ y, v y ^ 2 = 1) :
    (∑ x, ∑ y, M x y * (u x * v y)) ^ 4 ≤ swap M := by
  let G := fun x z => ∑ y, M x y * M z y
  have E : (∑ x, ∑ y, M x y * (u x * v y)) =
      ∑ y, v y * (∑ x, u x * M x y) := by
    rw [sum_comm]
    simp only [mul_sum, mul_assoc, mul_comm, mul_left_comm]
  have A := sum_mul_sq_le_sq_mul_sq univ v (fun y => ∑ x, u x * M x y)
  rw [hv, one_mul] at A
  have F : (∑ y, (∑ x, u x * M x y)^2) =
      ∑ t : X × X, (u t.1 * u t.2) * G t.1 t.2 := by
    simp only [sq, sum_mul, mul_sum, G, Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [F] at A
  have B := sum_mul_sq_le_sq_mul_sq univ (fun t : X × X => u t.1 * u t.2)
    (fun t => G t.1 t.2)
  have U : (∑ t : X × X, (u t.1 * u t.2)^2) = 1 := by
    simp only [Fintype.sum_prod_type, mul_pow, ← mul_sum, hu, mul_one]
  rw [U, one_mul] at B
  rw [E, show (4:ℕ) = 2*2 from rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) A 2).trans (B.trans_eq ?_)
  simp only [swap, Fintype.sum_prod_type, G, sq, sum_mul, mul_sum,
    mul_assoc, mul_comm, mul_left_comm]

theorem tilt (M : X → Y → ℝ) (W : X → X → Y → Y → ℝ)
    (hW : ∀ x z y w, 0 < W x z y w)
    (hs : ∀ x z y w, W x z y w * W x z w y = 1) :
    swap M ≤ ∑ x, ∑ z, ∑ y, ∑ w, W x z y w * (M x y * M z w)^2 := by
  unfold swap
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  let f := fun y w => W x z y w * (M x y * M z w)^2
  have aux (y w : Y) :
      2 * ((M x y * M z w) * (M x w * M z y)) ≤ f y w + f w y := by
    dsimp [f]
    apply le_of_mul_le_mul_left _ (hW x z y w)
    have h := sq_nonneg (W x z y w * (M x y * M z w) - (M x w * M z y))
    linear_combination h - (M x w * M z y)^2 * hs x z y w
  have r := sum_le_sum (s := univ) (fun y _ =>
    sum_le_sum (s := univ) fun w _ => aux y w)
  simp only [← mul_sum, sum_add_distrib] at r
  rw [show (∑ y, ∑ w, f w y) = ∑ y, ∑ w, f y w from sum_comm] at r
  change _ ≤ ∑ y, ∑ w, f y w
  linarith

theorem contrast (i j k l : ℝ) : (i - j) * (l - k) = -((i - j) * (k - l)) := by ring

/-- Scalar optimization in the two-copy score calculation. -/
theorem noise_exponent (a β t : ℝ) :
    let l := a*β^2/16
    8*l^2*t-a*l*β^2*t = 4*(-a^2*β^4*t/128) := by dsimp; ring

theorem noisy (p : X × Y → ℝ) (hp : ∀ i, 0 ≤ p i)
    (u : X → ℝ) (v : Y → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y)
    (su : ∑ x, u x = 1) (sv : ∑ y, v y = 1)
    (W : X → X → Y → Y → ℝ) (hW : ∀ x z y w, 0 < W x z y w)
    (hs : ∀ x z y w, W x z y w * W x z w y = 1)
    {r : ℝ} (hr : 0 ≤ r)
    (h : (∑ x, ∑ z, ∑ y, ∑ w, W x z y w * (p (x,y) * p (z,w))) ≤ r^4) :
    affinity p (fun t => u t.1 * v t.2) ≤ r := by
  let M := fun (x : X) (y : Y) => √(p (x,y))
  have a : ∑ x, (√(u x))^2 = 1 := by simpa only [Real.sq_sqrt (hu _)] using su
  have b : ∑ y, (√(v y))^2 = 1 := by simpa only [Real.sq_sqrt (hv _)] using sv
  have hh := (swap_bound M _ _ a b).trans (tilt M W hW hs)
  simp only [M, mul_pow, Real.sq_sqrt (hp _)] at hh
  unfold affinity
  rw [Fintype.sum_prod_type]
  simp only [Real.sqrt_mul (hu _)]
  exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) hr (hh.trans h)

theorem row_slack : ((35:ℝ)/36)^2 + 256 / 126^2 < (63/64)^2 := by norm_num

theorem row_bound {p tail : ℝ} (lo : 1/36 ≤ p) (hi : p ≤ 1)
    (h : tail ≤ 256/126^2) : (1-p)^2+tail ≤ ((63:ℝ)/64)^2 := by
  have k := pow_le_pow_left₀ (sub_nonneg.mpr hi) (show 1-p ≤ 35/36 by linarith) 2
  linarith [row_slack]

theorem cardinality_bound {s r b : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hb : 0 ≤ b) (h : b ≤ √s * r) : b^2 / r^2 ≤ s := by
  rw [div_le_iff₀ (by positivity)]
  simpa only [mul_pow, Real.sq_sqrt hs] using pow_le_pow_left₀ hb h 2

/-- Product of Hamming weights summed over all candidate words. -/
theorem hamming_sum [DecidableEq I] (x : I → Bool) (z : ℝ) :
    (∑ y : I → Bool, ∏ i, if x i = y i then (1:ℝ) else z) =
    (1+z)^Fintype.card I := by
  let f : I → Bool → ℝ := fun i b => if x i = b then 1 else z
  change (∑ y : I → Bool, ∏ i, f i (y i)) = _
  rw [← Fintype.prod_sum (κ := fun _ : I => Bool) f]
  have h (i : I) : ∑ b, f i b = 1+z := by
    rw [Fintype.sum_bool]
    dsimp [f]
    cases x i <;> simp [add_comm]
  simp only [h, prod_const, card_univ]

theorem hamming_moment [DecidableEq I] (x : I → Bool)
    (p : (I → Bool) → ℝ) (hp : ∀ y, p y ≤ (63/64:ℝ)^Fintype.card I) :
    (∑ y, p y * ∏ i, if x i = y i then (1:ℝ) else 1/128) ≤
      (8127/8192:ℝ)^Fintype.card I := by
  calc
    _ ≤ ∑ y : I → Bool, (63/64:ℝ)^Fintype.card I *
        ∏ i, if x i = y i then (1:ℝ) else 1/128 := by
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hp y) ?_
      apply prod_nonneg
      intro i _
      split <;> norm_num
    _ = _ := by
      rw [← mul_sum, hamming_sum, ← mul_pow]
      norm_num

/-- Identity for the difference of the expected observed counts on one side,
for d incident edges and clean counts i and j. -/
theorem observed (u d i j : ℝ) :
    ((1-u)*i+u*(d-i))-((1-u)*j+u*(d-j)) = (1-2*u)*(i-j) := by ring

/-- From a per-product bound to a bound on total variation for the mixture. -/
theorem tv_mixture {p : Ω → ℝ} {a : I → ℝ} {q : I → Ω → ℝ}
    (hp : ∀ z, 0 ≤ p z) (sp : ∑ z, p z = 1)
    (ha : ∀ i, 0 ≤ a i) (sa : ∑ i, a i = 1)
    (hq : ∀ i z, 0 ≤ q i z) (sq : ∀ i, ∑ z, q i z = 1)
    {r : ℝ} (hr : 0 ≤ r) (hc : ∀ i, affinity p (q i) ≤ r) :
    1 - (∑ z, |p z - ∑ i, a i * q i z|) / 2 ≤ √(Fintype.card I : ℝ) * r := by
  refine (overlap hp (q := fun z => ∑ i, a i * q i z) ?_ sp ?_).trans
    (mixture ha sa hq hr hc)
  · exact fun z => sum_nonneg fun i _ => mul_nonneg (ha i) (hq i z)
  · rw [sum_comm]
    simp only [← mul_sum, sq, mul_one, sa]

end Study024
