import FragLetters

/-! Block lower example for finite alphabets. The unconditioned target
probability may be set directly to z, since the geometric-sum inequality
bounds the price of every prescribed disagreement. -/
noncomputable section
namespace Frag.Letters
open Sparse Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {p b z : ℝ} {w : ℕ}

lemma block_cap (hp : 0 < p) (h1 : p < 1) (hb : 0 ≤ b) (hgeo : 1 ≤ b*geo p w)
    (M : Finset (Finset V)) (hm : Blocks w M) (X Z : Finset V) (hd : Disjoint X Z) :
    (product V hp h1).prob (event M X Z) ≤
      (p^(X.card+Z.card)*b^Z.card)*(1-p^w)^M.card := by
  have he : 1-p ≤ b*p*(1-p^w) := by
    have hh := le_mul_of_one_le_right (sub_nonneg.mpr h1.le) hgeo
    rw [mul_left_comm,geo_id,← mul_assoc] at hh
    exact hh
  have hz : 0 ≤ 1-p^w := sub_nonneg.mpr (pow_le_one₀ hp.le h1.le)
  refine (block_cyl hp h1 M hm X Z hd).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr h1.le) he Z.card)
      (pow_nonneg hp.le _)) (pow_nonneg hz _)).trans ?_
  rw [mul_pow,mul_pow,← mul_assoc,mul_assoc _ ((1-p^w)^Z.card),← pow_add]
  rw [show p^X.card*(b^Z.card*p^Z.card) = p^(X.card+Z.card)*b^Z.card by rw [pow_add]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz
    (sub_le_self _ (pow_nonneg hp.le _)) (blocks_hit M hm Z)) (by positivity)

theorem block_words (wrd : V → B) (hb : 2 ≤ Fintype.card B)
    (hp : 0 < p) (h1 : p < 1) (hw : 0 < w)
    (hgeo : 1 ≤ ((Fintype.card B:ℝ)-1)*geo p w) :
    ∃ (Y : Law (V → B)) (M : Finset (Finset V)),
      Sparse.cap Y p ∧ Blocks w M ∧ M.card = Fintype.card V / w ∧
        (Y.map (Sparse.agrees wrd)).prob (avoid id M) = 1 := by
  obtain ⟨M,hm,hsize,_⟩ := blocks_exists hw (univ : Finset V) (Fintype.card V / w)
    (by simpa using Nat.div_mul_le_self (Fintype.card V) w)
  have ha := product_avoid hp h1 M hm
  have hpos : 0 < (product V hp h1).prob (avoid id M) := by
    rw [ha]
    exact pow_pos (sub_pos.mpr (pow_lt_one₀ hp.le h1 hw.ne')) _
  obtain ⟨μ,hμ⟩ := Law.condition _ _ hpos
  have hc : cylinders μ ((Fintype.card B:ℝ)-1) p := by
    intro X Z hd
    rw [hμ]
    apply (div_le_iff₀ hpos).mpr
    rw [ha]
    exact block_cap hp h1 (by exact sub_nonneg.mpr (by exact_mod_cast
      (show 1 ≤ Fintype.card B by omega))) hgeo M hm X Z hd
  obtain ⟨Y,hY,he⟩ := lift wrd hb hc
  refine ⟨Y,M,hY,hm,hsize,?_⟩
  rw [he,hμ]
  simp only [and_self,div_self hpos.ne']

/-- Beyond the upper endpoint a source can avoid the target at every
location while obeying all the required cylinder bounds. -/
theorem avoids_everywhere (wrd : V → B) (hb : 2 ≤ Fintype.card B)
    (hz : 1/((Fintype.card B:ℝ)-1) ≤ z) :
    ∃ Y : Law (V → B), Sparse.cap Y z ∧
      (Y.map (Sparse.agrees wrd)).prob (· = ∅) = 1 := by
  have hb' : (0:ℝ) < (Fintype.card B:ℝ)-1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < Fintype.card B by omega))
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hc : cylinders (Law.point (∅ : Finset V)) ((Fintype.card B:ℝ)-1) z := by
    intro X Z _
    by_cases h : X = ∅
    · simp [Law.prob,Law.point,h,cylinder]
      rw [← mul_pow]
      exact one_le_pow₀ ((div_le_iff₀ hb').mp hz)
    · simp [Law.prob,Law.point,h,cylinder]
      positivity
  obtain ⟨Y,hY,he⟩ := lift wrd hb hc
  exact ⟨Y,hY,by rw [he]; simp [Law.prob,Law.point]⟩

end Frag.Letters
