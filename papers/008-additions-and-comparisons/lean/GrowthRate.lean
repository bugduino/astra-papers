import Parse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Astra.Rate
noncomputable section
open Real Filter
variable {γ δ : ℝ} {M L r : ℕ}

def alpha : ℝ := Real.log 256 / Real.log 100

lemma absorb (hδ : 0 < δ) (A : ℕ) :
    ∃ n : ℕ, ∀ L : ℕ, n ≤ L →
      ((A*L^181*100^L : ℕ) : ℝ) ≤ exp (L * (log 100 + δ)) := by
  have ha : (0:ℝ) < A+1 := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 181 (Real.one_lt_exp_iff.mpr hδ)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (A+1:ℝ) by positivity)))
  refine ⟨n,fun L hL => ?_⟩
  have he : (L:ℝ)^181 * (A+1:ℝ) < 1 * exp δ ^ L :=
    (div_lt_div_iff₀ (pow_pos (exp_pos _) _) ha).mp (hn L hL)
  push_cast
  rw [mul_add,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 100),mul_comm (100^L : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [show (0:ℝ) ≤ (L:ℝ)^181 by positivity]

lemma rates (h : γ < alpha) :
    ∃ δ : ℝ, 0 < δ ∧ γ*(log 100+δ) < log 256 := by
  have h100 : 0 < log 100 := Real.log_pos (by norm_num)
  have he := (lt_div_iff₀ h100).mp h
  by_cases hp : 0 < γ
  · refine ⟨(log 256 - γ*log 100)/(2*γ),div_pos (by linarith) (by positivity),?_⟩
    rw [mul_add,← mul_div_assoc,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity : 0 < 2*γ)]
    nlinarith [mul_pos (sub_pos.mpr he) hp]
  · exact ⟨1,by norm_num,by linarith⟩

lemma width_control {N L : ℕ} (hN : 0 < N) (hl : 100 ≤ L) (a : ℝ) (ha : 0 < a)
    (hu : log ((5*N+1 : ℕ) : ℝ) < (L+100 : ℝ)*a)
    {B : ℕ} (hb : 2*a/log 2 + 1 ≤ B) :
    CNF.width N ≤ B*L ∧ CNF.width (4*N) ≤ B*L := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hv : 0 < 4*N := by omega
  have hh : (2:ℝ)^(Nat.log 2 (4*N)) ≤ ((5*N+1:ℕ):ℝ) := by
    exact_mod_cast (Nat.pow_log_le_self 2 hv.ne').trans (show 4*N ≤ 5*N+1 by omega)
  have he := (Real.log_le_log (by positivity) hh).trans_lt hu
  rw [Real.log_pow] at he
  have hl' : (100:ℝ) ≤ L := by exact_mod_cast hl
  have hr : ((Nat.log 2 (4*N):ℝ)+1) ≤ (B:ℝ)*L := by
    have hc : ((Nat.log 2 (4*N):ℝ)) ≤ 2*a/log 2 * L := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hlog]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ (L:ℝ) by positivity)]
  have hr' : Nat.log 2 (4*N) + 1 ≤ B*L := by exact_mod_cast hr
  simp only [CNF.width,if_neg hv.ne',if_neg hN.ne']
  exact ⟨(Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1).trans hr',hr'⟩

lemma choose_scale (hγ : 0 ≤ γ) (h : γ < alpha) (A : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ r : ℕ, let L := 100*r;
      0 < N ∧ 2^51 ≤ r ∧
      (5*(N:ℝ)+1)^γ ≤ (256:ℝ)^L ∧
      ∃ B : ℕ, 1 ≤ B ∧ CNF.width N ≤ B*L ∧ CNF.width (4*N) ≤ B*L ∧
        64*B*L*(A*L^180*100^L) ≤ 5*N+1 := by
  obtain ⟨δ,hd,hgap⟩ := rates h
  let a := log 100 + δ
  have ha : 0 < a := add_pos (Real.log_pos (by norm_num)) hd
  have hg : 0 < log 256 - γ*a := sub_pos.mpr hgap
  obtain ⟨B,hB⟩ := exists_nat_gt (2*a/log 2 + 1)
  have hb : 1 ≤ B := by
    have : (0:ℝ) < 2*a/log 2 := div_pos (by positivity) (Real.log_pos (by norm_num))
    have he : (1:ℝ) < B := by linarith
    exact_mod_cast he.le
  obtain ⟨n,hn⟩ := absorb hd (64*B*A)
  obtain ⟨m,hm⟩ := exists_nat_gt (100*γ*a/(log 256 - γ*a))
  let R := 2^51+n+m
  obtain ⟨N₀,h0⟩ := exists_nat_gt (exp (R*(100*a)))
  refine ⟨N₀,fun N hN => ?_⟩
  let M := 5*N+1
  have hm0 : 0 < M := by unfold M; omega
  have hlower : exp (R*(100*a)) ≤ (M:ℝ) := h0.le.trans
    (by exact_mod_cast (show N₀ ≤ M by unfold M; omega))
  have hn0 : 0 < N := by
    have hz : (0:ℝ) < N₀ := (exp_pos _).trans h0
    exact (show 0 < N₀ by exact_mod_cast hz).trans_le hN
  let r := ⌊log M / (100*a)⌋₊
  let L := 100*r
  have hr : R ≤ r := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < (100:ℝ)*a)).mpr
    ((Real.le_log_iff_exp_le (by exact_mod_cast hm0 : (0:ℝ) < M)).mpr hlower))
  have hr' : 2^51 ≤ r := by unfold R at hr; omega
  have hl : 100 ≤ L := by unfold L; omega
  have he : exp ((L:ℝ)*a) ≤ (M:ℝ) := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    have hf := (le_div_iff₀ (by positivity : 0 < (100:ℝ)*a)).mp (Nat.floor_le
      (div_nonneg (Real.log_natCast_nonneg M) (by positivity : 0 ≤ (100:ℝ)*a)))
    change (r:ℝ)*(100*a) ≤ log M at hf
    unfold L
    push_cast
    linarith
  have hu : log M < ((L:ℝ)+100)*a := by
    have hf := (div_lt_iff₀ (by positivity : 0 < (100:ℝ)*a)).mp
      (Nat.lt_floor_add_one (log M / (100*a)))
    change log M < ((r:ℝ)+1)*(100*a) at hf
    unfold L
    push_cast
    linarith
  have hw := width_control hn0 hl a ha hu hB.le
  refine ⟨r,hn0,hr',?_,B,hb,hw.1,hw.2,?_⟩
  · rw [show 5*(N:ℝ)+1 = M by unfold M; push_cast; ring]
    rw [rpow_def_of_pos (by positivity),← exp_log (by positivity : (0:ℝ)<256^L),exp_le_exp,log_pow]
    have hml : (m:ℝ) ≤ L := by exact_mod_cast (show m ≤ L by unfold L; unfold R at hr; omega)
    have hx := (div_lt_iff₀ hg).mp (hm.trans_le hml)
    nlinarith [mul_le_mul_of_nonneg_right hu.le hγ]
  · have hh := (hn L (by unfold L; unfold R at hr; omega)).trans he
    have hnat : 64*B*A*L^181*100^L ≤ M := by exact_mod_cast hh
    change 64*B*L*(A*L^180*100^L) ≤ M
    exact (le_of_eq (by ring)).trans hnat

#print axioms choose_scale
end
end Astra.Rate
