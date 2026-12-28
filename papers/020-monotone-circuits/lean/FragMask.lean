import FragTrials

/-! Mask-spread from independent product trials. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {π : X → ℝ}
  {row : X → Finset V} {q R p : ℝ} {r j : ℕ} {K : Finset V → Finset V → ℝ}
  {M : Finset V → ℝ}

def InsideSupport (row : X → Finset V) (π : X → ℝ) (U F : Finset V) :=
  F ⊆ U ∧ ∃ x, 0 < π x ∧ row x = F

def witness (row : X → Finset V) (π : X → ℝ) (B : Finset V) :=
  if h : Hit row π B then row (Classical.choose h) else ∅

omit [Fintype V] [DecidableEq V] [Fintype X] in
lemma witness_mem {B : Finset V} (h : Hit row π B) : InsideSupport row π B (witness row π B) := by
  rw [witness,dif_pos h]
  exact ⟨(Classical.choose_spec h).2,_,(Classical.choose_spec h).1,rfl⟩

lemma cap_scale (hq : 0 < q) (hq1 : q ≤ 1) (hp : 0 < p) (hr : 0 < r)
    {T U : Finset V} (ht : T ≠ ∅) :
    (↑(4*r : ℕ) : ℝ) * p^T.card * shifted q T U ≤
      ((q/(2*p))^T.card)⁻¹ * (2*r*ber q U) := by
  have hh : shifted q T U ≤ ber q U / q^T.card := by
    rw [le_div_iff₀ (by positivity)]
    unfold shifted
    rw [plant_eq q T U]
    split <;> simp [ber_nn hq.le hq1]
  have hc : (2:ℝ) ≤ 2^T.card := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ T.card from card_pos.mpr (nonempty_iff_ne_empty.mpr ht))
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (↑(4*r : ℕ) : ℝ)*p^T.card)) ?_
  rw [div_pow,inv_div,mul_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hu := ber_nn hq.le hq1 U
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity))
      (by positivity))
  exact le_of_eq (by field_simp; ring)

omit [Fintype X] in
lemma trial_support (h : Trials (Hit row π) p q (4*r) K M)
    (hq : 0 < q) (hq1 : q ≤ 1) (hp : 0 < p) (hr : 0 < r)
    (U : Finset V) (hu : 0 < ber q U) (hm : 2*r*ber q U ≤ ∑ B, K U B) :
    Supports (q/(2*p)) (InsideSupport row π U) := by
  let G (B : Finset V) := True
  have hk : 2*r*ber q U ≤ mass (K U) G := by simpa [G,mass] using hm
  have hk0 := lt_of_lt_of_le (by positivity) hk
  let w := restrict (K U) G
  have hw : ∀ B, 0 ≤ w B := restrict_nn (h.nn U) _
  have hs : ∑ B, w B = 1 := restrict_sum hk0
  have hc : Cap (q/(2*p)) w id := by
    refine cap_of_mass hw fun T => ?_
    by_cases ht : T = ∅
    · simpa [ht,mass] using hs.le
    change mass (restrict (K U) G) (fun B => T ⊆ B) ≤ _
    rw [restrict_sub (fun _ _ => trivial),div_le_iff₀ hk0]
    exact (h.cap T U).trans ((cap_scale hq hq1 hp hr ht).trans
      (mul_le_mul_of_nonneg_left hk (by positivity)))
  have he (B : Finset V) (hb : 0 < w B) := h.sub U B (restrict_pos (h.nn U) hb).1
  have hcw := hc.shrink (D' := witness row π) fun B hb => (witness_mem (he B hb).2).1
  refine ⟨push w (witness row π), hcw.push_spread,?_,?_⟩
  · rw [push_mass,hs]
  · intro F hF
    obtain ⟨B,hB,rfl⟩ := push_pos hF
    have hh := witness_mem (he B hB).2
    exact ⟨hh.1.trans (he B hB).1,hh.2⟩

omit [Fintype X] in
lemma trial_failure (h : Trials (Hit row π) p q (4*r) K M)
    (hq : 0 < q) (hq1 : q ≤ 1) (hp : 0 < p) (hr : 0 < r) :
    fail q (fun U => Supports (q/(2*p)) (InsideSupport row π U)) ≤ (2/3:ℝ)^r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm (U : Finset V) : 0 ≤ M U := (ber_nn hq.le hq1 _).trans (h.base U)
  calc
    _ ≤ ∑ U, tiny r * M U := by
      refine sum_le_sum fun U _ => ?_
      split
      · exact mul_nonneg (tiny_pos _).le (hm _)
      · rename_i hbad
        rcases (ber_nn hq.le hq1 U).eq_or_lt with hz|hz
        · rw [← hz]; exact mul_nonneg (tiny_pos _).le (hm _)
        have hcount := h.count r U
        rw [Nat.cast_mul,Nat.cast_ofNat] at hcount
        have hlt : (∑ B, K U B) < 2*r*ber q U := lt_of_not_ge
          (fun hge => hbad (trial_support h hq hq1 hp hr U hz hge))
        linarith [mul_le_mul_of_nonneg_right hr' hz.le]
    _ ≤ tiny r * (21/20)^(4*r) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left h.moment (tiny_pos _).le
    _ ≤ _ := by
      rw [tiny,pow_mul,← inv_pow,← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Lemma maskspread with failure probability (2/3)^r for every r
satisfying 4r p ≤ q. Taking p = 2^24 rounds(j)/R gives spread
q R / (2^25 rounds(j)). The sample-size cap j may be smaller than
the number of cells. -/
theorem maskspread (h : Cap R π row) (hm : ∑ i, π i = 1)
    (hj : ∀ x, 0 < π x → (row x).card ≤ j)
    (hR : 0 < R) (hp : (rounds j : ℝ) * 2^24 ≤ p*R)
    (hr : 0 < r) (hbudget : (↑(4*r : ℕ) : ℝ)*p ≤ q) (hq1 : q ≤ 1) :
    fail q (fun U => Supports (q/(2*p)) (InsideSupport row π U)) ≤ (2/3:ℝ)^r := by
  have hp0 : 0 < p := pos_of_mul_pos_left
    (lt_of_lt_of_le (by unfold rounds; positivity) hp) hR.le
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hbudget
  have hp1 : p ≤ 1 := le_trans (le_mul_of_one_le_left hp0.le
    (show (1:ℝ) ≤ (↑(4*r : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ 4*r by omega)))
    (hbudget.trans hq1)
  obtain ⟨K,M,hK⟩ := trials _ hp0 (hit h hm hj hR hp hp1) hbudget hq1
  exact trial_failure hK hq hq1 hp0 hr

end Frag
