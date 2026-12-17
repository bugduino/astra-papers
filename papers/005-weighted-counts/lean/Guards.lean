import Mathlib.Algebra.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local estimates for the rounding and continuation comparisons in §11
and the arithmetic implementation of an AND gate in §13. -/
namespace Guards
noncomputable section

def clip (m x : ℝ) := min m (max 0 x)
def rounding (m z : ℝ) := clip m (2 * (z - m))
def penalty (m z : ℝ) := min (clip m (2*z-m)) (clip m (4*m-2*z))
def continuing (m t z : ℝ) := clip m (8*(z-t))
def stopPenalty (m t z : ℝ) := min (clip m (8*z-4*t)) (clip m (8*t-4*z))

variable {m t z x : ℝ}

lemma middle (h : 0 < clip m x) (g : clip m x < m) : 0 < x ∧ x < m := by
  have a : max 0 x < m := (min_lt_iff.mp g).resolve_left (lt_irrefl _)
  have b : 0 < max 0 x := (lt_min_iff.mp h).2
  exact ⟨(lt_max_iff.mp b).resolve_left (lt_irrefl _), (le_max_right _ _).trans_lt a⟩

lemma high (h : m ≤ x) : clip m x = m :=
  min_eq_left (h.trans (le_max_right _ _))

lemma low (h : 0 ≤ m) (g : x ≤ 0) : clip m x = 0 := by
  rw [clip, max_eq_left g, min_eq_right h]

lemma nonneg (h : 0 ≤ m) (x : ℝ) : 0 ≤ clip m x := le_min h (le_max_left _ _)

theorem rounding_fractional (a : 0 < rounding m z) (b : rounding m z < m) :
    penalty m z = m := by
  obtain ⟨h, g⟩ := middle a b
  rw [penalty, high (by linarith : m ≤ 2*z-m), high (by linarith : m ≤ 4*m-2*z), min_self]

theorem continuing_fractional {D : ℝ} (hd : 1 ≤ D) (ht : 0 < t)
    (hz : z = D*(m-t)) (a : 0 < continuing m t z) (b : continuing m t z < m) :
    stopPenalty m t z = m := by
  obtain ⟨h, g⟩ := middle a b
  have hm : t < m := by
    by_contra! e
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ D) (sub_nonpos.mpr e)
    linarith
  have hmt : m-t ≤ z := by
    rw [hz]
    exact le_mul_of_one_le_left (sub_nonneg.mpr hm.le) hd
  rw [stopPenalty, high (by linarith : m ≤ 8*z-4*t), high (by linarith : m ≤ 8*t-4*z), min_self]

theorem rounding_clear (h : 0 ≤ m) (e : 2*z ≤ m ∨ 2*m ≤ z) : penalty m z = 0 := by
  rcases e with e|e
  · rw [penalty, low h (by linarith : 2*z-m ≤ 0), min_eq_left (nonneg h _)]
  · rw [penalty, low h (by linarith : 4*m-2*z ≤ 0), min_eq_right (nonneg h _)]

theorem continuing_clear (h : 0 ≤ m) (e : 2*z ≤ t ∨ 2*t ≤ z) :
    stopPenalty m t z = 0 := by
  rcases e with e|e
  · rw [stopPenalty, low h (by linarith : 8*z-4*t ≤ 0), min_eq_left (nonneg h _)]
  · rw [stopPenalty, low h (by linarith : 8*t-4*z ≤ 0), min_eq_right (nonneg h _)]

def err (p : ℝ) (b : Bool) := if b then 1-p else p

theorem and_error {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (a b : Bool) : err (p*q) (a && b) ≤ err p a + err q b := by
  have l := mul_nonneg hp (sub_nonneg.mpr hq')
  have r := mul_nonneg hq (sub_nonneg.mpr hp')
  have both := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')
  cases a <;> cases b <;> simp only [err, Bool.and_true, Bool.and_false,
    Bool.false_eq_true, if_true, if_false] <;> linarith

theorem and_total (p q : ℝ) : p*q + ((1-p)+p*(1-q)) = 1 := by ring

#print axioms rounding_fractional
#print axioms continuing_fractional
#print axioms rounding_clear
#print axioms continuing_clear
#print axioms and_total
#print axioms and_error
end
end Guards


namespace Clearing

/-- The extra factors include the trial weight and the reciprocal total weight. -/
theorem degree_slack (N H : ℕ) :
    2 + N*(H+1) < (N+2)*(H+2) := by
  nlinarith

/-- For Section 14, take a to be the coordinate prefactor, p the stripped base,
q the stripped denominator and u the added monomial including its coefficient.
A noncoordinate prime c cannot divide a or u. -/
theorem exclude_prime {R : Type*} [CommRing R] {a p q u c : R} {n : ℕ}
    (hc : Prime c) (ha : ¬ c ∣ a) (hu : ¬ c ∣ u)
    (hpq : p ∣ q) (h : c ∣ a * p^n) : ¬ c ∣ q + u := by
  have hp := hc.dvd_of_dvd_pow ((hc.dvd_or_dvd h).resolve_left ha)
  have hq := dvd_trans hp hpq
  intro hsum
  exact hu (by simpa using dvd_sub hsum hq)

#print axioms degree_slack
#print axioms exclude_prime
end Clearing
