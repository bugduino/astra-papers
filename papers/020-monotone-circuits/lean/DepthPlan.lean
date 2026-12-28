import DepthMax

/-! Accounting conditions for successive restorations. x is
m^(a/192). The loss for a large part pays for all temporary queries,
and the next size scale shrinks by at least x^12. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical

def debit (x : ℝ) := -log (1 - (x^96)⁻¹) + (x^24)⁻¹ * log 2

def fee (N J : ℕ) := 6 * (J+1:ℝ) * log N

structure Bills (B : Type) [Fintype B] (N t L J n : ℕ) (x G G' τ : ℝ) : Prop where
  count : (n:ℝ)+J ≤ t / (2*x^24)
  extra : (J:ℝ) ≤ t/4
  decrease : 0 < log (G/G')
  shrink : log 2 + fee N J ≤ (t/x^12) * log (G/G')
  paid : -log (cut N (100*L)) + (x^24)⁻¹ *
      (log 2 - t * log (Fintype.card B/G) + fee N J) + τ * ((n:ℝ) + J) ≤ 0

structure Scale (V M B : Type) [Fintype V] [DecidableEq V] [Fintype M] [Fintype B]
    (N k : ℕ) (x ρ A G τ : ℝ) (row col : ℕ → ℝ) : Prop where
  big : 2 ≤ x
  Nge : 2 ≤ N
  nle : Fintype.card V ≤ N
  cover : (N:ℝ) ≤ (x^12)^k
  pos : 0 < ρ
  lt : ρ < 1
  Apos : 0 < A
  Gpos : 0 < G
  tpos : 0 ≤ τ
  row1 : ∀ i, i ≤ k → 1 ≤ row i
  rowM : ∀ i, i ≤ k → row i ≤ Fintype.card M
  rowMon : ∀ i, i < k → row i ≤ row (i+1)
  rowCost : ∀ i, i ≤ k → x^192 ≤ row i ∧ A ≤ row i * (1-(x^96)⁻¹)
  colCost : ∀ i, i ≤ k → G ≤ col i ∧ col i ≤ Fintype.card B
  plan : ∀ i, i < k → ∀ t : ℕ, x^96 ≤ t → t ≤ N → ∃ L n J,
    Schedule V B N (row (i+1)) ρ (col (i+1)) t L n ∧
    Budget (row (i+1)) (row i) (cut N (100*L)) J ∧
    Bills B N t L J n x (col (i+1)) (col i) τ

variable {I M B : Type} [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq M]
    [Fintype B] [Nonempty B] [DecidableEq B] [Nonempty M]
    {C T D : Finset (I × M)} {z : I → B} {Y Q : Cols I M B}
    {X : Rows I M} {x ρ A G τ θ : ℝ} {row col : ℕ → ℝ}
    {N J n k L t i : ℕ}

def WidthCap (T : Finset (I × M)) (Y : Cols I M B) (G θ : ℝ) :=
  ∀ D Q, Cheap T Y G D Q → ((D \ T).card : ℝ) ≤ θ

def Done (C T : Finset (I × M)) (z : I → B) (X : Rows I M) (Y : Cols I M B)
    (x A G τ θ : ℝ) (p : Finset I) (j : ℕ)
    (q : Finset I) (w : I → B) (l : ℕ) :=
  (l:ℝ) ≤ j + θ/x^24 ∧ q.card + j ≤ p.card + l ∧ Agrees (dom C) z w ∧
    ∃ (C' T' : Finset (I × M)) (X' : Rows I M) (Y' : Cols I M B) (ax ay : ℝ),
      C ⊆ C' ∧ dom C' ⊆ q ∧ (T'.card : ℝ) ≤ T.card + 2*θ ∧ Stable A G C' T' w X' Y' ∧
      Cost X X' C.card C'.card ax ∧ Cost Y Y' T.card T'.card ay ∧
      ax + (x^24)⁻¹ * ay + τ*l ≤ debit x + τ*j

omit [Nonempty M] [Nonempty B] [DecidableEq B] in
lemma next_width {G' : ℝ} (hN : 2 ≤ N) (hG : 0 < G) (hg : 0 < G')
    (hb : Bills B N t L J n x G G' τ)
    (hs : PatternSlack G Y T ((N:ℝ)^(6*(J+1)))) :
    WidthCap T Y G' (t/x^12) := by
  intro D Q h
  exact le_of_mul_le_mul_right ((h.size hg hG hN hs).trans hb.shrink) hb.decrease


omit [Nonempty M] [Nonempty B] [DecidableEq B] in
lemma query_charge (hx : 2 ≤ x) (ht : (t:ℝ) ≤ θ)
    (hb : (n:ℝ)+J ≤ t/(2*x^24)) {m j l : ℕ} (hm : m ≤ j + n + J)
    (hl : (l:ℝ) ≤ m + ((t:ℝ)/x^12)/x^24) :
    (l:ℝ) ≤ j + θ/x^24 := by
  have hx' : 0 < x := by linarith
  have h12 : 2 ≤ x^12 := hx.trans (by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ x) (show 1 ≤ 12 by decide))
  have h₁ := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) t) (by norm_num) h12)
    (show 0 ≤ x^24 by positivity)
  rw [show (t:ℝ)/2/x^24 = t/(2*x^24) by ring] at h₁
  have h₂ : (m:ℝ) ≤ j + (n:ℝ) + J := by exact_mod_cast hm
  linarith only [h₁,h₂,hl,hb,div_le_div_of_nonneg_right ht (show 0 ≤ x^24 by positivity),
    show (t:ℝ)/(2*x^24)*2 = t/x^24 by field_simp; ring]

omit [Nonempty M] [Nonempty B] [DecidableEq B] in
lemma cell_charge (hx : 2 ≤ x) (ht : (t:ℝ) ≤ θ)
    (hb : (J:ℝ) ≤ t/4) {a b c d : ℕ} (hh : c ≤ b + J) (hd : (b:ℝ) ≤ a + θ)
    (hl : (d:ℝ) ≤ c + 2*((t:ℝ)/x^12)) :
    (d:ℝ) ≤ a + 2*θ := by
  have h4 : 4 ≤ x^12 := (show 4 ≤ x^2 by nlinarith).trans
    (pow_le_pow_right₀ (by linarith) (show 2 ≤ 12 by decide))
  have h₁ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) t) (by norm_num) h4
  have h₂ : (c:ℝ) ≤ b + (J:ℝ) := by exact_mod_cast hh
  linarith

variable (s : Scale (I × M) M B N k x ρ A G τ row col)

include s in
omit [Nonempty B] [DecidableEq B] in
theorem Scale.small (hi : i ≤ k) (hx : RowState (row i) C T X)
    (hy : Frozen C D z Y) (hp : Pattern (col i) Y D)
    (ht : ((D \ T).card : ℝ) < x^96) :
    ∃ X' : Rows I M, Stable A G C D z X' Y ∧
      Cost X X' C.card C.card (-log (1 - (x^96)⁻¹)) := by
  have h1 := s.big
  have h2 : 1 < x^96 := one_lt_pow₀ (by linarith) (by decide)
  have hR := zero_lt_one.trans_le (s.row1 i hi)
  obtain ⟨hl,ha⟩ := s.rowCost i hi
  refine small_case hx hy hp hR s.Apos ha s.Gpos (s.colCost _ hi).1
    (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ h2) ?_
  rw [div_le_iff₀ hR]
  refine ht.le.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hl
    (inv_nonneg.mpr (by linarith))))
  rw [show (192:ℕ) = 96+96 by decide,pow_add,inv_mul_cancel_left₀ (by linarith)]

end Comparison.Depth
