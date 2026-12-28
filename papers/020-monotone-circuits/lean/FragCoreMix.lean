import FragCorePiece

/-! Mixture construction by removing planted pieces. We choose the same
mixture for every test function. -/
noncomputable section
namespace Frag.Mixture
open Sparse Finset
open scoped Classical
variable {V : Type} [Fintype V] [LinearOrder V]
  {p t r N δ τ σ W : ℝ} {u : ℕ}

abbrev Core (V : Type) (u : ℕ) := {T : Finset V // T.card < u}
def sample (t : ℝ) (P : Law (Core V u)) (G : Finset V → ℝ) :=
  P.E fun T => planted t G T.val

lemma piece_mix (h : CoreRates p t r N δ τ σ W u) (hn : Fintype.card V ≤ N)
    (n : ℕ) (A : Finset (Finset V)) (ha : A.card < n) :
    ∃ P : Law (Core V u), ∀ G : Finset V → ℝ, (∀ x, 0 ≤ G x ∧ G x ≤ 1) →
      |test p r A G - size p A * sample t P G| ≤ size p A*σ + τ := by
  induction n generalizing A with
  | zero => omega
  | succ n ih =>
    have hnn (A : Finset (Finset V)) : 0 ≤ size p A :=
      sum_nonneg fun x _ => (ber_pos h.hp h.hp1 x).le
    by_cases hsmall : size p A < τ
    · have hpos : 0 < u := by
        by_contra! hz
        have hbad := h.hsize
        rw [Nat.eq_zero_of_le_zero hz,pow_zero] at hbad
        exact (not_le_of_gt hbad) h.hτ1
      refine ⟨Law.point ⟨∅,hpos⟩,?_⟩
      intro G hG
      have htest (r : ℝ) (hr : 0 < r) (hr' : r < 1) (T : Finset V) :
          0 ≤ planted r G T ∧ planted r G T ≤ 1 := by
        refine ⟨sum_nonneg fun x _ => mul_nonneg (ber_pos hr hr' x).le (hG _).1,?_⟩
        rw [← ber_sum r V]
        exact sum_le_sum fun x _ => mul_le_of_le_one_right (ber_pos hr hr' x).le (hG _).2
      have hlow : 0 ≤ test p r A G := sum_nonneg fun x _ =>
        mul_nonneg (ber_pos h.hp h.hp1 x).le (htest r h.hr h.hr1 x).1
      have hhigh : test p r A G ≤ size p A := sum_le_sum fun x _ =>
        mul_le_of_le_one_right (ber_pos h.hp h.hp1 x).le (htest r h.hr h.hr1 x).2
      have hlow' := mul_nonneg (hnn A) (htest t h.ht h.ht1 ∅).1
      have hhigh' := mul_le_of_le_one_right (hnn A) (htest t h.ht h.ht1 ∅).2
      change |test p r A G - size p A * planted t G ∅| ≤ _
      rw [abs_le]
      constructor <;> linarith [mul_nonneg (hnn A) h.hσ.le]
    obtain ⟨T,ht,hpos,hpiece⟩ := piece h hn A (le_of_not_gt hsmall)
    let B := part A T
    let C := A \ B
    have hs : B ⊆ A := filter_subset _ _
    have hb : 0 < B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
      intro h; change 0 < size p B at hpos; simp [h,size] at hpos))
    have hc : C.card < n := by unfold C; rw [card_sdiff hs]; have := card_le_card hs; omega
    obtain ⟨P,hP⟩ := ih C hc
    have he : size p C + size p B = size p A := sum_sdiff hs
    have hp : 0 < size p A := by linarith [hnn C]
    let y := size p B/size p A
    have hy : 0 ≤ y := div_nonneg hpos.le hp.le
    have hy' : y ≤ 1 := (div_le_one hp).mpr (by linarith [hnn C])
    let Q := Law.mix y hy hy' P (Law.point (⟨T,ht⟩ : Core V u))
    refine ⟨Q,?_⟩
    intro G hG
    have hg : test p r C G + test p r B G = test p r A G := sum_sdiff hs
    have he' : size p A * sample t Q G =
        size p C * sample t P G + size p B * planted t G T := by
      change size p A * ((1-y)*sample t P G + y*planted t G T) = _
      rw [mul_add,← mul_assoc,← mul_assoc,mul_sub,mul_one,
        show size p A * y = size p B from mul_div_cancel₀ _ hp.ne',
        show size p A - size p B = size p C by linarith]
    rw [he',← hg,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (hP G hG) (hpiece G hG)).trans (le_of_eq ?_))
    change _ + size p B * σ = _
    rw [← he]; ring

end Frag.Mixture
