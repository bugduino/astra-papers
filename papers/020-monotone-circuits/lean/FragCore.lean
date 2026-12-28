import FragCoreScale

/-! The full conditional mixture conclusion of Section 4, with the
paper's logarithmic large density and arbitrary constant factors. -/
noncomputable section
namespace Frag.Mixture
open Sparse Finset Filter
open Real (log exp logb)
variable {β γ c b d ε : ℝ} {u : ℕ}

def bigRate (b N : ℝ) := b / (⌈logb 2 (2*N)⌉₊:ℝ)^2

lemma big_rate (hγ : 0 < γ) (hb : 0 < b) :
    ∀ᶠ N : ℝ in atTop, 2 ≤ N^γ * bigRate b N ∧ bigRate b N ≤ 1/2 := by
  have ha : 0 < γ/4 := by positivity
  have ha' : 0 < γ/2 := by positivity
  have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    log_affine ha ((log 2)⁻¹) 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*b+1)*log 2)),
    (tendsto_rpow_atTop ha').eventually (eventually_ge_atTop (2/b))] with
    N hn hu hl hp
  have hn' : 0 < N := by linarith
  let L : ℝ := ⌈logb 2 (2*N)⌉₊
  have he : logb 2 (2*N) = 1 + (log 2)⁻¹*log N := by
    rw [Real.logb,Real.log_mul (by norm_num) hn'.ne',add_div,div_self h2.ne',inv_mul_eq_div]
  have hlog : 0 < logb 2 (2*N) := Real.logb_pos (by norm_num) (by linarith)
  have hlo : 2*b+1 ≤ L := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [he,inv_mul_eq_div]
    exact ((le_div_iff₀ h2).mpr hl).trans (le_add_of_nonneg_left zero_le_one)
  have hhi : L ≤ N^(γ/4) := by
    refine (Nat.ceil_lt_add_one hlog.le).le.trans ?_
    rw [he]
    linarith
  have hp' : 0 < L := by linarith
  have hsq : L^2 ≤ N^(γ/2) := by
    refine (pow_le_pow_left₀ hp'.le hhi 2).trans (le_of_eq ?_)
    rw [← Real.rpow_mul_natCast hn'.le]
    congr 1; push_cast; ring
  change 2 ≤ N^γ*(b/L^2) ∧ b/L^2 ≤ 1/2
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hh : 2 ≤ N^(γ/2)*b := (div_le_iff₀ hb).mp hp
    have hh' := mul_le_mul hh hsq (sq_nonneg L) (by positivity)
    rw [mul_right_comm,← Real.rpow_add hn',add_halves] at hh'
    exact hh'
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (L-1)]

/-- There is a single law of cores of size below u, independent of the test
event on the larger mask. Its independent union with a product sample
changes every [0,1]-valued test by at most ε. -/
theorem core_mixture (hd : 0 < d) (hu : d < u) (hβ : 0 < β) (hc : 0 < c)
    (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ (V : Type) [Fintype V] [LinearOrder V],
      Fintype.card V ≤ N → c*N^(-β) < bigRate b N ∧
        ∀ A : Finset (Finset V), (c*N^(-β))^d ≤ size (c*N^(-β)) A →
          Close (c*N^(-β)) (bigRate b N) ε A u := by
  obtain ⟨γ,hγ,hh⟩ := calibrate hd hu hβ hc hε
  filter_upwards [hh,big_rate hγ hb] with N h h'
  exact fun V _ _ hn => h V hn _ h'.1 h'.2

end Frag.Mixture
