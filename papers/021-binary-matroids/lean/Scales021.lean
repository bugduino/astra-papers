import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Scales021
noncomputable section
/-- n blocks of b bits, m tests and at most c truncated terms. l=2^(b/128). -/
structure Size (n b m c d l : ℕ) : Prop where
  ld : 2 ≤ l
  hd : 1 ≤ d
  hn : 128*d ≤ n
  bits : 2^b = l^128
  index : 2^n ≤ l^(2*d)
  tests : m ≤ l^2
  terms : c ≤ l^2
  traces : 2 * (1+n*b)^(4*d) ≤ l^16

def mass (n d l : ℕ) := l^(128*n-16*d)
def cost (n d l : ℕ) := l^(128*(n-128*d))
def scoreMin (n d l : ℕ) : ℝ := (l : ℝ)^(256*n-384*d)
def p (l : ℕ) : ℝ := (l : ℝ)^96
def δ (l : ℕ) : ℝ := (l : ℝ)^16

variable {n b m c d l r D g a : ℕ}

private lemma rank_budget (h : Size n b m c d l) (hr : r ≤ l^(8*d)) (hD : D = (2^b)^n)
    (hg : g ≤ 2^n * (2^b)^d) :
    (m * (c * (cost n d l + cost n d l)) + r * (g * (g * (c * (c * (cost n d l + cost n d l)))))) *
      (D^3 * c^2) < (l^(256*n - 384*d))^2 := by
  have hd := h.hd
  have hn := h.hn
  have hl := h.ld
  have hl1 : 1 ≤ l := by omega
  have d0 : D = l^(128*n) := by rw [hD, h.bits, pow_mul]
  have g0 : g ≤ l^(130*d) := by
    refine hg.trans ?_
    rw [h.bits]
    calc
      _ ≤ l^(2*d) * (l^128)^d := Nat.mul_le_mul_right _ h.index
      _ = _ := by rw [← pow_mul, ← pow_add, show 2*d + 128*d = 130*d by omega]
  have double : cost n d l + cost n d l ≤ l^(128*(n-128*d)+1) := by
    rw [← two_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ hl
  let t := 128*(n-128*d) + 1
  let u := 8*d + (130*d + (130*d + (2 + (2 + t))))
  have left : m * (c * (cost n d l + cost n d l)) ≤ l^u := by
    calc
      _ ≤ l^2 * (l^2 * l^t) := Nat.mul_le_mul h.tests (Nat.mul_le_mul h.terms double)
      _ ≤ _ := by
        rw [← pow_add, ← pow_add]
        apply pow_le_pow_right₀ hl1
        unfold u
        omega
  have right : r * (g * (g * (c * (c * (cost n d l + cost n d l))))) ≤ l^u := by
    unfold u
    simp only [pow_add]
    exact Nat.mul_le_mul hr (Nat.mul_le_mul g0 (Nat.mul_le_mul g0
      (Nat.mul_le_mul h.terms (Nat.mul_le_mul h.terms double))))
  calc
    _ ≤ (l^u + l^u) * ((l^(128*n))^3 * (l^2)^2) := by
      rw [d0]
      exact Nat.mul_le_mul (Nat.add_le_add left right)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.terms _))
    _ ≤ l^(u+1) * ((l^(128*n))^3 * (l^2)^2) := by
      apply Nat.mul_le_mul_right
      rw [← two_mul, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hl
    _ < _ := by
      simp only [← pow_mul, ← pow_add]
      apply pow_lt_pow_right₀ (show 1 < l by omega)
      unfold u t
      omega

private lemma first_budget (h : Size n b m c d l) (hr : r ≤ l^(8*d)) (hD : D = (2^b)^n)
    (ha : D ≤ 2^n * a) :
    scoreMin n d l + (c:ℝ) * ((D:ℝ) * (↑(r * mass n d l):ℝ) +
      (↑(r * mass n d l):ℝ) * D) ≤ (a:ℝ) * (D - (c:ℝ)) := by
  have hd := h.hd
  have hn := h.hn
  have hl := h.ld
  have hl1 : 1 ≤ l := by omega
  have d0 : D = l^(128*n) := by rw [hD, h.bits, pow_mul]
  have a0 : l^(128*n-2*d) ≤ a := by
    have H := ha.trans (Nat.mul_le_mul_right a h.index)
    rw [d0, show 128*n = 2*d+(128*n-2*d) by omega, pow_add] at H
    exact le_of_mul_le_mul_left H (pow_pos (by omega) _)
  have four : 4 ≤ l^2 := Nat.pow_le_pow_left hl 2
  have h1 : 4 * l^(256*n-384*d) ≤ a*D := by
    calc
      _ ≤ l^2 * l^(256*n-384*d) := Nat.mul_le_mul_right _ four
      _ ≤ l^(128*n-2*d) * l^(128*n) := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hl1 (by omega)
      _ ≤ a*D := by rw [d0]; exact Nat.mul_le_mul_right _ a0
  have h2 : 4 * c * (r * mass n d l) ≤ a := by
    calc
      _ ≤ l^2 * l^2 * (l^(8*d) * l^(128*n-16*d)) :=
        Nat.mul_le_mul (Nat.mul_le_mul four h.terms) (Nat.mul_le_mul_right _ hr)
      _ ≤ l^(128*n-2*d) := by
        simp only [← pow_add]
        exact pow_le_pow_right₀ hl1 (by omega)
      _ ≤ a := a0
  have h3 : 4*c ≤ D := by
    rw [d0]
    refine (Nat.mul_le_mul four h.terms).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hl1 (by omega)
  have x1 : 4 * scoreMin n d l ≤ (a:ℝ)*D := by unfold scoreMin; exact_mod_cast h1
  have x2 : 4 * (c:ℝ) * (↑(r * mass n d l):ℝ) * D ≤ (a:ℝ)*D := by
    exact_mod_cast Nat.mul_le_mul_right D h2
  have x3 : (a:ℝ) * (4 * (c:ℝ)) ≤ (a:ℝ)*D := by
    exact_mod_cast Nat.mul_le_mul_left a h3
  linarith only [x1,x2,x3]


/-- The scale inequalities used in extraction, the two masked estimates
and the final rank contradiction. -/
theorem budgets (h : Size n b m c d l) (hr : r ≤ l^(8*d)) (hD : D = (2^b)^n)
    (hg : g ≤ 2^n * (2^b)^d) (ha : D ≤ 2^n * a) :
  1 ≤ p l ∧ p l ≤ (2:ℝ)^b ∧ 0 < δ l ∧ 0 < scoreMin n d l ∧
  2 * (1 + (n:ℝ)*b)^(4*d) ≤ δ l ∧
  ((2:ℝ)^b)^n < ((2:ℝ)^b / p l)^(d+1) * mass n d l ∧
  4 * (c:ℝ) * δ l * (l:ℝ)^64 ≤ p l ∧
  scoreMin n d l * 2 * (2 * p l ^ d * δ l)^2 ≤ (mass n d l : ℝ)^2 ∧
  scoreMin n d l + (c:ℝ) * ((D:ℝ) * (↑(r * mass n d l):ℝ) + (↑(r * mass n d l):ℝ) * D) ≤
    (a:ℝ) * (D - (c:ℝ)) ∧
  ((m * (c * (cost n d l + cost n d l)) + r * (g * (g * (c * (c * (cost n d l + cost n d l))))) : ℕ) : ℝ) *
    ((D:ℝ)^3 * (c:ℝ)^2) < (scoreMin n d l)^2 := by
  have hd := h.hd
  have hn := h.hn
  have hl := h.ld
  have hl1 : 1 ≤ l := by omega
  have hlr : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hlpos : (0:ℝ) < l := zero_lt_one.trans hlr
  have bits : (2:ℝ)^b = (l:ℝ)^128 := by exact_mod_cast h.bits
  have four : 4 ≤ l^2 := Nat.pow_le_pow_left hl 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, first_budget h hr hD ha, ?_⟩
  · exact one_le_pow₀ hlr.le
  · rw [bits]
    exact pow_le_pow_right₀ hlr.le (by decide : 96 ≤ 128)
  · exact pow_pos hlpos _
  · exact pow_pos hlpos _
  · unfold δ
    exact_mod_cast h.traces
  · rw [bits]
    have div : (l:ℝ)^128 / p l = (l:ℝ)^32 := by
      unfold p
      rw [div_eq_iff (pow_ne_zero _ hlpos.ne'), ← pow_add]
    rw [div, mass, Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_lt_pow_right₀ hlr (by omega)
  · have H : 4 * c * l^16 * l^64 ≤ l^96 := by
      calc
        _ ≤ l^2 * l^2 * l^16 * l^64 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul four h.terms))
        _ ≤ _ := by
          simp only [← pow_add]
          exact pow_le_pow_right₀ hl1 (by decide)
    unfold δ p
    exact_mod_cast H
  · have H : l^(256*n-384*d) * 2 * (2 * (l^96)^d * l^16)^2 ≤ (mass n d l)^2 := by
      calc
        _ ≤ l^(256*n-384*d) * l^1 * (l^1 * (l^96)^d * l^16)^2 := by
          rw [pow_one]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl)
            (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)) _)
        _ ≤ _ := by
          unfold mass
          simp only [← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hl1 (by omega)
    unfold scoreMin δ p
    exact_mod_cast H
  · unfold scoreMin
    exact_mod_cast rank_budget h hr hD hg

end
end Scales021
