import Agreement.Restore
import Agreement.Symmetry

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n j : ℕ}
  {D S C : Submodule F (Mat F n)} {b s h g k : ℝ}

theorem three_spaces (t : Triple D S C b)
    (frac : Fractions s h g k) (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ))
    (hd : (h-s/100)*n^2 ≤ (finrank F D:ℝ))
    (hs : (g-s/100)*n^2 ≤ (finrank F S:ℝ))
    (hc : (k-s/100)*n^2 ≤ (finrank F C:ℝ))
    (j3 : 3 ≤ (j:ℝ)*s) (j4 : (j:ℝ)*s ≤ 4) :
    Triple (F:=F) (n:=n) ⊤ ⊤ ⊤ (9*j*b) := by
  have sn : 96 ≤ s*n := by rw [mul_comm]; exact (div_le_iff₀ sg).mp hn
  have n96 : 96 ≤ (n:ℝ) := by nlinarith only [sn,mul_le_mul_of_nonneg_right s1 (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have lo {a : ℝ} {U : Submodule F (Mat F n)} (d : (a-s/100)*n^2 ≤ (finrank F U:ℝ))
      (ha : s ≤ a) : gap U ≤ (1-99*s/100)*n^2 := by
    unfold gap
    linarith only [d,mul_le_mul_of_nonneg_right ha (sq_nonneg (n:ℝ))]
  have hi {a : ℝ} {U : Submodule F (Mat F n)} (d : (a-s/100)*n^2 ≤ (finrank F U:ℝ))
      (ha : 1-s^2/128 ≤ a) : gap U ≤ (s/50)*n^2 := by
    have e : 1 - s/50 ≤ a - s/100 := by nlinarith
    unfold gap
    linarith only [d,mul_le_mul_of_nonneg_right e (sq_nonneg (n:ℝ))]
  rcases frac with ⟨x,y,z,⟨a,c⟩|⟨a,c⟩|⟨a,c⟩⟩
  · exact t.cycle.cycle.finish sg sn n96 (lo hc z) (hi hd a) (hi hs c) j3 j4
  · exact t.cycle.finish sg sn n96 (lo hs y) (hi hc c) (hi hd a) j3 j4
  · exact t.finish sg sn n96 (lo hd x) (hi hs a) (hi hc c) j3 j4

theorem copies (sg : 0 < s) (s1 : s ≤ 1) :
    ∃ j : ℕ, 3 ≤ (j:ℝ)*s ∧ (j:ℝ)*s ≤ 4 := by
  refine ⟨⌈3/s⌉₊,(div_le_iff₀ sg).mp (Nat.le_ceil _),?_⟩
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3/s)) sg
  rw [add_mul,div_mul_cancel₀ _ sg.ne',one_mul] at h
  linarith

theorem final_price {a w : ℝ} (sg : 0 < s) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (j4 : (j:ℝ)*s ≤ 4) : 9*j*(641*a*w/s^2) ≤ 24000*a*w/s^3 := by
  rw [← mul_div_assoc,show s^3 = s*s^2 by ring, ← div_div (24000*a*w) s (s^2)]
  apply (div_le_div_iff_of_pos_right (by positivity)).mpr
  apply (le_div_iff₀ sg).mpr
  nlinarith only [mul_le_mul_of_nonneg_right j4 (mul_nonneg ha hw),mul_nonneg ha hw]
end
end Agreement
