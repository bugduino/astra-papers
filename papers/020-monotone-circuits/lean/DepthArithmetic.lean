import DepthSwitch

/-! Exact separation of scales. We charge at most t/x^68 for each
source of overhead. The weighted column gain is ≥ t/(2*x^30). -/
noncomputable section
namespace Comparison.Depth
open Finset Frag Real
open scoped Classical
variable {B : Type} [Fintype B] {G G' τ x : ℝ} {K H N L n t J : ℕ}

lemma log_gain (hx : 1 ≤ x) :
    1/(2*x^6) ≤ log (1+(x^6)⁻¹) := by
  have hp : 0 < x := by linarith
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  rw [show 1-(1+(x^6)⁻¹)⁻¹ = 1/(x^6+1) by field_simp]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [one_le_pow₀ (n:=6) hx])

lemma qbill (hx : 128 ≤ x) (hK : (K:ℝ)+H ≤ x) (hn : n ≤ K*L)
    (hl : (L:ℝ) ≤ 2*(x^72)⁻¹*t) :
    (n:ℝ) + (H*L : ℕ) ≤ t/x^70 := by
  have hp : 0 < x := by linarith
  have h₁ : (n:ℝ) + (H*L : ℕ) ≤ ((K:ℝ)+H) * L := by
    rw [add_mul]
    exact_mod_cast Nat.add_le_add_right hn (H*L)
  refine h₁.trans ((mul_le_mul hK hl (by positivity) hp.le).trans ?_)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = 2*t/x := by field_simp; ring
    _ ≤ _ := (div_le_iff₀ hp).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) t])

lemma overhead (hx : 128 ≤ x) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ t/x^70)
    {a : ℝ} (ha : a ≤ x) :
    100 * u * a ≤ t/x^68 := by
  have hp : 0 < x := by linarith
  calc
    _ ≤ 100 * (t/x^70) * x := (mul_le_mul_of_nonneg_left ha (by positivity)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (by norm_num)) hp.le)
    _ = 100 * (t:ℝ) / x / x^68 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right
        ((div_le_iff₀ hp).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) t])) (by positivity)

lemma scaled_loss (hx : 128 ≤ x) (t : ℕ) :
    5 * (t/x^68) ≤ (x^24)⁻¹ * (t * (1/(2*x^6))) := by
  have hp : 0 < x := by linarith
  rw [show (x^24)⁻¹ * (t * (1/(2*x^6))) = (t:ℝ)/(2*x^30) by ring,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 10*x^30 ≤ x^68 := calc
    _ ≤ x*x^30 := by gcongr; linarith
    _ = x^31 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) t)]

lemma scaled_shrink (hx : 128 ≤ x) (t : ℕ) :
    2 * (t/x^68) ≤ (t/x^12) * (1/(2*x^6)) := by
  have hp : 0 < x := by linarith
  rw [show (t/x^12) * (1/(2*x^6)) = (t:ℝ)/(2*x^18) by ring,← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 4*x^18 ≤ x^68 := calc
    _ ≤ x*x^18 := by gcongr; linarith
    _ = x^19 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) t)]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem bills (hx : 128 ≤ x) (hN : 2 ≤ N) (hn : log N ≤ x)
    (ht : x^96 ≤ t) (hpos : 0 < L)
    (hL : L ≤ J) (hq : (n:ℝ) + J ≤ t/x^70)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ x)
    (hg : 1 + (x^6)⁻¹ ≤ Fintype.card B/G) (he : G/G' = 1+(x^6)⁻¹) :
    Bills B N t L J n x G G' τ := by
  have hp : 0 < x := by linarith
  have h1 : 1 ≤ x := by linarith
  have hJ : (J:ℝ) ≤ t/x^70 := (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans hq
  have hLp : (1:ℝ) ≤ L := by exact_mod_cast hpos
  have hL' := Nat.cast_le (α:=ℝ) |>.mpr hL
  have hnp : 0 ≤ log N := log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hfee : fee N J ≤ t/x^68 := by
    unfold fee
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hnp) (overhead hx (Nat.cast_nonneg J) hJ hn)
    linarith
  have hcut : -log (cut N (100*L)) ≤ t/x^68 := by
    rw [cut,log_inv,neg_neg,log_pow]
    push_cast
    exact overhead hx (Nat.cast_nonneg L) (hL'.trans hJ) hn
  have htime : τ * ((n:ℝ) + J) ≤ t/x^68 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 100)) hτ).trans
      (overhead hx (by positivity) hq hτ')
  have htwo : log 2 ≤ t/x^68 := by
    have hh := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    refine le_trans (by linarith : log 2 ≤ 1) ((one_le_div (by positivity)).mpr ?_)
    exact (pow_le_pow_right₀ h1 (show 68 ≤ 96 by decide)).trans ht
  have hlog := log_gain h1
  have hgg := hlog.trans (log_le_log (by positivity) hg)
  have he' : 1/(2*x^6) ≤ log (G/G') := he.symm ▸ hlog
  refine ⟨hq.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_),
    hJ.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_),
    lt_of_lt_of_le (by positivity) he',?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ x) (by positivity : 0 ≤ x^24)).trans
      ((show x*x^24 = x^25 by ring).le.trans (pow_le_pow_right₀ h1 (by decide)))
  · exact (show 4 ≤ x by linarith).trans (by
      simpa using pow_le_pow_right₀ h1 (show 1 ≤ 70 by decide))
  · exact (show log 2 + fee N J ≤ 2*(t/x^68) by linarith only [htwo,hfee]).trans
      ((scaled_shrink hx t).trans (mul_le_mul_of_nonneg_left he' (by positivity)))
  have hlo := (scaled_loss hx t).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hgg (Nat.cast_nonneg t)) (by positivity))
  have hhi : (x^24)⁻¹*(log 2 + fee N J) ≤ 2*(t/x^68) :=
    (mul_le_mul_of_nonneg_left (add_le_add htwo hfee)
      (by positivity : 0 ≤ (x^24)⁻¹)).trans
        ((mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1))).trans_eq
          (by ring))
  linarith only [hcut,htime,hlo,hhi,show 0 ≤ t/x^68 by positivity]

end Comparison.Depth
