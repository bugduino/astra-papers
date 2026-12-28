import SparseMoment

/-! Estimate for a small input seen through the independent-union
channel, with explicit low-level and high-level terms. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]
  {p t r N B M : ℝ} (P : Law (Finset V))

omit [LinearOrder V] in
theorem level_decomp (u : ℕ) (H : Finset V → ℝ) :
    (∑ D, H D) = (∑ j ∈ range u, ∑ D ∈ powersetCard j (univ : Finset V), H D) +
      (∑ D, if u ≤ D.card then H D else 0) := by
  simp only [powersetCard_eq_filter,powerset_univ,sum_filter]
  rw [sum_comm,← sum_add_distrib]
  exact sum_congr rfl fun D _ => by
    by_cases h : D.card < u <;> simp [h,show u ≤ D.card ↔ ¬ D.card < u from not_lt.symm]

theorem norm_le (hp : 0 < p) (h1 : p < 1)
    (hcap : ∀ x, P.mass x ≤ B * Frag.ber p x) :
    (∑ D, weight p ^ D.card * moment p P.mass D ^ 2) ≤ B := by
  rw [parseval hp h1]
  calc
    _ ≤ ∑ x, B * P.mass x := by
      refine sum_le_sum fun x _ => ?_
      rw [div_le_iff₀ (ber_pos hp h1 _),sq,mul_right_comm B]
      exact mul_le_mul_of_nonneg_right (hcap _) (P.mass_nn _)
    _ = _ := by rw [← mul_sum,P.mass_sum,mul_one]

def lowTerm (u : ℕ) (N B M W : ℝ) :=
  (W * levelC (B*(2*N)^u))^u * (M+N⁻¹)

theorem low_channel (hp : 0 < p) (h1 : p < 1) (hN : 1 ≤ N) (hn : Fintype.card V ≤ N)
    (hc : 1 ≤ B) (hcap : ∀ x, P.mass x ≤ B * Frag.ber p x)
    (hm : 0 < M) (h : ∀ i, P.E (fun x => |bit p i x|) ≤ M)
    (u : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    (∑ j ∈ range u, ∑ D ∈ powersetCard j (univ : Finset V),
       W ^ D.card * moment p P.mass D ^ 2) ≤ 1 + u * lowTerm u N B M W := by
  let C := B*(2*N)^u
  have hc' : 1 ≤ C := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (by linarith))
  have hn' : 0 < N := by linarith
  have hL : 1 ≤ levelC C := by unfold levelC; linarith [Real.log_nonneg hc']
  have hl : 0 ≤ lowTerm u N B M W := by
    change 0 ≤ (W * levelC C)^u * (M+N⁻¹)
    positivity
  have he (j) (hj : j ∈ range u) :
      (∑ D ∈ powersetCard j (univ : Finset V), W ^ D.card * moment p P.mass D ^ 2) ≤
        (if j = 0 then 1 else 0) + lowTerm u N B M W := by
    by_cases hz : j = 0
    · subst j
      simpa [moment,char,P.mass_sum] using hl
    have hj' := (mem_range.mp hj).le
    have hcap' (x) : P.mass x * (2*N)^j ≤ C * Frag.ber p x := by
      unfold C
      rw [mul_right_comm B]
      exact mul_le_mul (hcap _) (pow_le_pow_right₀ (by linarith) hj') (by positivity)
        ((P.mass_nn _).trans (hcap _))
    rw [if_neg hz,zero_add]
    calc
      _ = W^j * level P p j := by
        unfold level
        rw [mul_sum]
        exact sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2]
      _ ≤ W^j * (levelC C^j * (M+N⁻¹)) :=
        mul_le_mul_of_nonneg_left (level_low P hp h1 hN hn hc' j (Nat.pos_of_ne_zero hz)
          hcap' hm h) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,← mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hW hL) hj') (by positivity)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  simp
  split <;> norm_num

def smoothing (u : ℕ) (N B M W p : ℝ) :=
  (u : ℝ)*lowTerm u N B M W + (W*p)^u * B

theorem smooth_test (hp : 0 < p) (h1 : p < 1) (ht : 0 < t) (ht1 : t < 1)
    (hr : 0 < r) (hr' : r < 1) (he : p*(1-r)+r = t)
    (hN : 1 ≤ N) (hn : Fintype.card V ≤ N) (hc : 1 ≤ B)
    (hcap : ∀ x, P.mass x ≤ B * Frag.ber p x)
    (hm : 0 < M) (h : ∀ i, P.E (fun x => |bit p i x|) ≤ M)
    (u : ℕ) {W : ℝ} (hW : 1 ≤ W) (hwt : weight t ≤ W) (hwp : W*p ≤ 1)
    (F : Finset V → ℝ) (hf : ∀ i, 0 ≤ F i ∧ F i ≤ 1) :
    ((∑ i, Frag.ber t i * F i) -
      ∑ x, P.mass x * ∑ w, Frag.ber r w * F (w ∪ x))^2 ≤
      smoothing u N B M W p := by
  obtain ⟨Q,hQ⟩ := union_exists hr hr' P.mass P.mass_nn P.mass_sum
  rw [← hQ, Q.expand]
  refine (test_distance (ber_pos ht ht1) (Frag.ber_sum t V) Q.mass_sum F hf).trans ?_
  rw [← parseval ht ht1]
  have hpt : 0 ≤ weight t := inv_nonneg.mpr (mul_nonneg ht.le (sub_nonneg.mpr ht1.le))
  have hpp : 0 < weight p := inv_pos.mpr (mul_pos hp (sub_pos.mpr h1))
  have hW' : 0 ≤ W := by linarith
  have hh (D : Finset V) :
      weight t ^ D.card * moment t Q.mass D ^ 2 ≤ W ^ D.card * moment p P.mass D ^ 2 := by
    rw [union_moment hr he hQ,mul_pow,← mul_assoc]
    have hr0 := sub_nonneg.mpr hr'.le
    have hr1 := sub_le_self (1:ℝ) hr.le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply le_trans (mul_le_of_le_one_right (pow_nonneg hpt _)
      (pow_le_one₀ (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)))
    exact pow_le_pow_left₀ hpt hwt _
  apply le_trans (sub_le_sub (sum_le_sum (s:=univ) (fun D _ => hh D)) (le_refl 1))
  rw [level_decomp u]
  have hu := low_channel P hp h1 hN hn hc hcap hm h u hW
  have ha : W ≤ W*p*weight p := by
    unfold weight
    rw [← div_eq_mul_inv,le_div_iff₀ (mul_pos hp (sub_pos.mpr h1))]
    nlinarith [mul_nonneg hW' (sq_nonneg p)]
  have he' (D : Finset V) :
      (if u ≤ D.card then W ^ D.card * moment p P.mass D ^ 2 else 0) ≤
      (W*p)^u * (weight p ^ D.card * moment p P.mass D ^ 2) := by
    split
    · rename_i hD
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      refine le_trans (pow_le_pow_left₀ hW' ha _) ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hwp hD)
        (pow_nonneg hpp.le _)
    · positivity
  have hb := sum_le_sum (s:=univ) (fun D _ => he' D)
  rw [← mul_sum] at hb
  have hfin := hb.trans (mul_le_mul_of_nonneg_left (norm_le P hp h1 hcap)
    (by positivity : 0 ≤ (W*p)^u))
  unfold smoothing
  linarith

end Sparse
