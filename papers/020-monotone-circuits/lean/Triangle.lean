import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Local steps for monotone circuits for clique and approximate matching. -/
namespace Comparison

def Increasing (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃a b x y⦄, a ≤ x → b ≤ y → f a b ≤ f x y

theorem child {f : ℝ → ℝ → ℝ} (hf : Increasing f) {a b x y : ℝ}
    (h : f a b > f x y) : a > x ∨ b > y := by
  by_contra! h'
  exact (not_le_of_gt h) (hf h'.1 h'.2)

-- A surviving subset with score z represents the union of two maximizing sets.
theorem positive {f : ℝ → ℝ → ℝ} (hf : Increasing f) {a b x y z : ℝ}
    (hx : a ≤ x) (hy : b ≤ y) (hu : f x y ≤ z) : f a b ≤ z :=
  (hf hx hy).trans hu

-- On a good coloring every retained score has an injective supporting union.
theorem negative {f : ℝ → ℝ → ℝ} (hf : Increasing f) {a b x y z : ℝ}
    (hx : x ≤ a) (hy : y ≤ b) (hu : z ≤ f x y) : z ≤ f a b :=
  hu.trans (hf hx hy)

-- The pointwise implication on the chosen halves, including ties on the row.
theorem median {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (P : X → Y → Prop)
    (cover : ∀ x y, f x ≤ g y ∨ P x y) (b : ℝ) :
    (∀ x y, f x ≤ b → b ≤ g y → f x ≤ g y) ∧
    (∀ x y, b ≤ f x → g y < b → P x y) := by
  refine ⟨fun _ _ h h' => h.trans h', ?_⟩
  intro x y h h'
  exact (cover x y).resolve_left (not_le_of_gt (h'.trans_le h))

-- Density on the complementary event in the forbidden-edge coupling.
noncomputable def rest (w f : ℝ) := (1 - w * f) / (1 - w)

theorem mixture {w f : ℝ} (hw : w < 1) :
    w * f + (1 - w) * rest w f = 1 := by
  unfold rest
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hw.ne')]
  ring

theorem bounds {p w f : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hw : 0 ≤ w) (hc : w ≤ 1 - p) (hf : 0 ≤ f) (h : f ≤ 1 / (1 - p)) :
    0 ≤ rest w f ∧ rest w f ≤ 1 / p ∧ f ≤ 1 / p := by
  have hw' : 0 < 1 - w := by linarith
  have hp'' : 0 < 1 - p := by linarith
  have h1 := (le_div_iff₀ hp'').mp h
  have h2 : w * f ≤ 1 := calc
    w * f ≤ (1 - p) * f := mul_le_mul_of_nonneg_right hc hf
    _ ≤ 1 := by rwa [mul_comm]
  unfold rest
  refine ⟨div_nonneg (by linarith) hw'.le, (div_le_div_iff₀ hw' hp).mpr ?_,
    (le_div_iff₀ hp).mpr ?_⟩
  · have aux : 1 - w * f ≤ 1 := sub_le_self _ (mul_nonneg hw hf)
    exact (mul_le_mul_of_nonneg_right aux hp.le).trans (by linarith)
  · exact (mul_le_mul_of_nonneg_left (show p ≤ 1-p by linarith) hf).trans h1

theorem joint {u v both : ℝ} (hu : 1/10 ≤ u) (hv : 95/100 ≤ v)
    (union : u + v - both ≤ 1) : 1/20 ≤ both := by linarith

end Comparison
