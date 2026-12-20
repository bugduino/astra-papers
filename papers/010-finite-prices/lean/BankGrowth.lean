import GrowthRate
import Parse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace Astra.Finite.Bank
noncomputable section
open Real Filter
variable {γ δ : ℝ} {M L r : ℕ}

def alpha : ℝ := Real.log 108 / Real.log 48
def beta : ℝ := Real.log 36 / Real.log 48

lemma absorb (hδ : 0 < δ) (A : ℕ) :
    ∃ n : ℕ, ∀ L : ℕ, n ≤ L →
      ((A*L^181*48^L : ℕ) : ℝ) ≤ exp (L * (log 48 + δ)) := by
  have ha : (0:ℝ) < A+1 := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 181 (Real.one_lt_exp_iff.mpr hδ)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (A+1:ℝ) by positivity)))
  refine ⟨n,fun L hL => ?_⟩
  have he : (L:ℝ)^181 * (A+1:ℝ) < 1 * exp δ ^ L :=
    (div_lt_div_iff₀ (pow_pos (exp_pos _) _) ha).mp (hn L hL)
  push_cast
  rw [mul_add,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 48),mul_comm (48^L : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [show (0:ℝ) ≤ (L:ℝ)^181 by positivity]

lemma rates (h : γ < 1 / log 48) :
    ∃ δ : ℝ, 0 < δ ∧ γ*(log 48+δ) < 1 := by
  have h100 : 0 < log 48 := Real.log_pos (by norm_num)
  have he := (lt_div_iff₀ h100).mp h
  by_cases hp : 0 < γ
  · refine ⟨(1 - γ*log 48)/(2*γ),div_pos (by linarith) (by positivity),?_⟩
    rw [mul_add,← mul_div_assoc,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity : 0 < 2*γ)]
    nlinarith [mul_pos (sub_pos.mpr he) hp]
  · exact ⟨1,by norm_num,by linarith⟩

set_option maxHeartbeats 600000 in
lemma choose_scale (hγ : 0 ≤ γ) (h : γ < 1 / log 48) (A : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ r : ℕ, let L := 504*r;
      0 < N ∧ 2^100 ≤ r ∧
      log ((5*N+1:ℕ):ℝ)*γ ≤ L ∧
      ∃ B : ℕ, 1 ≤ B ∧ CNF.width N ≤ B*L ∧ CNF.width (4*N) ≤ B*L ∧
        64*B*L*(A*L^180*48^L) ≤ 5*N+1 := by
  obtain ⟨δ,hd,hgap⟩ := rates h
  let a := log 48 + δ
  have ha : 0 < a := add_pos (Real.log_pos (by norm_num)) hd
  have hg : 0 < 1 - γ*a := sub_pos.mpr hgap
  obtain ⟨B,hB⟩ := exists_nat_gt (12*a/log 2 + 1)
  have hb : 1 ≤ B := by
    have : (0:ℝ) < 12*a/log 2 := div_pos (by positivity) (Real.log_pos (by norm_num))
    have he : (1:ℝ) < B := by linarith
    exact_mod_cast he.le
  obtain ⟨n,hn⟩ := absorb hd (64*B*A)
  obtain ⟨m,hm⟩ := exists_nat_gt (504*γ*a/(1 - γ*a))
  let R := 2^100+n+m
  obtain ⟨N₀,h0⟩ := exists_nat_gt (exp (R*(504*a)))
  refine ⟨N₀,fun N hN => ?_⟩
  let M := 5*N+1
  have hm0 : 0 < M := by unfold M; omega
  have hlower : exp (R*(504*a)) ≤ (M:ℝ) := h0.le.trans
    (by exact_mod_cast (show N₀ ≤ M by unfold M; omega))
  have hn0 : 0 < N := by
    have hz : (0:ℝ) < N₀ := (exp_pos _).trans h0
    exact (show 0 < N₀ by exact_mod_cast hz).trans_le hN
  let r := ⌊log M / (504*a)⌋₊
  let L := 504*r
  have hr : R ≤ r := Nat.le_floor ((le_div_iff₀ (by positivity : 0 < (504:ℝ)*a)).mpr
    ((Real.le_log_iff_exp_le (by exact_mod_cast hm0 : (0:ℝ) < M)).mpr hlower))
  have hr' : 2^100 ≤ r := by unfold R at hr; omega
  have hl : 504 ≤ L := by unfold L; omega
  have he : exp ((L:ℝ)*a) ≤ (M:ℝ) := by
    rw [← Real.le_log_iff_exp_le (by positivity)]
    have hf := (le_div_iff₀ (by positivity : 0 < (504:ℝ)*a)).mp (Nat.floor_le
      (div_nonneg (Real.log_natCast_nonneg M) (by positivity : 0 ≤ (504:ℝ)*a)))
    change (r:ℝ)*(504*a) ≤ log M at hf
    unfold L
    push_cast
    linarith
  have hu : log M < ((L:ℝ)+504)*a := by
    have hf := (div_lt_iff₀ (by positivity : 0 < (504:ℝ)*a)).mp
      (Nat.lt_floor_add_one (log M / (504*a)))
    change log M < ((r:ℝ)+1)*(504*a) at hf
    unfold L
    push_cast
    linarith
  have hw := Astra.Rate.width_control hn0 (by omega : 100 ≤ L) (6*a) (by positivity) (show log (M:ℝ) < (L+100 : ℝ)*(6*a) by linarith only [hu, ha, mul_pos (by positivity : 0 < (L:ℝ)) ha]) (B:=B) (by convert hB.le using 2; ring)
  refine ⟨r,hn0,hr',?_,B,hb,hw.1,hw.2,?_⟩
  · change log (M:ℝ)*γ ≤ (L:ℝ)
    have hml : (m:ℝ) ≤ L := by exact_mod_cast (show m ≤ L by unfold L; unfold R at hr; omega)
    have hx := (div_lt_iff₀ hg).mp (hm.trans_le hml)
    linarith only [hx, mul_le_mul_of_nonneg_right hu.le hγ]
  · have hh := (hn L (by unfold L; unfold R at hr; omega)).trans he
    have hnat : 64*B*A*L^181*48^L ≤ M := by exact_mod_cast hh
    change 64*B*L*(A*L^180*48^L) ≤ M
    exact (le_of_eq (by ring)).trans hnat

#print axioms choose_scale
end
end Astra.Finite.Bank
