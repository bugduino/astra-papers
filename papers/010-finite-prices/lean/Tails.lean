import FiniteShared

namespace Astra.Finite
noncomputable section
open Classical Finset Real
variable {m d g c k h r ell n B T a : ℕ}

lemma power (j : ℕ) : (j:ℝ) + 1 ≤ 2^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma half_life (hm : 0 < m) (hh : h ≤ m) (hd : 2*m*a ≤ d*h) :
    2^a * ((m:ℝ) - h/2)^d ≤ (m:ℝ)^d := by
  have pm : (0:ℝ) < m := by exact_mod_cast hm
  let t := (h:ℝ)/(2*m)
  have st : 0 ≤ 1 - t := by
    have hh' : (h:ℝ) ≤ m := by exact_mod_cast hh
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (2:ℝ)*m)).mpr (by linarith))
  have rt : (a:ℝ) ≤ d*t := by
    have hd' : (2:ℝ)*m*a ≤ d*(h:ℝ) := by exact_mod_cast hd
    unfold t
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  have ea : (2:ℝ)^a ≤ exp a := by
    have := Real.add_one_le_exp 1
    have ep : (2:ℝ) ≤ exp 1 := by linarith
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) ep a
  have er : 1 - t ≤ exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have he : (2:ℝ)^a * (1-t)^d ≤ 1 := calc
    _ ≤ exp a * (exp (-t))^d :=
      mul_le_mul ea (pow_le_pow_left₀ st er _) (by positivity) (by positivity)
    _ = exp (a + d*(-t)) := by rw [Real.exp_add,Real.exp_nat_mul]
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [show (m:ℝ) - h/2 = (1-t)*m by unfold t; field_simp; ring,mul_pow,← mul_assoc]
  simpa using mul_le_mul_of_nonneg_right he (pow_nonneg pm.le d)

lemma budget_tail (hm : 0 < m) (hh : h ≤ m)
    (hd : 2*m*(r + k/ell) ≤ d*h) (hc : c ≤ 2^a) (space : a+d+g+r ≤ m) :
    2^r * budgetRate m d c g k ell h ≤ 2 := by
  have he := half_life hm hh hd
  have hc' : (c:ℝ) ≤ 2^a := by exact_mod_cast hc
  have h1 : (c:ℝ)*2^d*2^g*2^r ≤ 2^m := calc
    _ ≤ (2:ℝ)^a*2^d*2^g*2^r := by gcongr
    _ = 2^(a+d+g+r) := by simp only [pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) space
  rw [pow_add] at he
  unfold budgetRate totalLarge
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ (m:ℝ)^d),
    mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^m)]

def precision (B : ℕ) : ℝ := 2^(B+2)
def grid (B : ℕ) := 2^(8*(B+1))

lemma grid_pos (B : ℕ) : 0 < grid B := by unfold grid; positivity

lemma loss_tail (hn : n ≤ B) (hk : k ≤ B) (hd : d ≤ B) (hr : r ≤ B) :
    2^r * (loss n k (grid B) + d*loss n k (grid B)) ≤ 1 := by
  have hup : ∀ i ≤ B, (2:ℝ)^i ≤ 2^B :=
    fun i hi => pow_le_pow_right₀ (by norm_num) hi
  have all : ∀ i ≤ B, (i:ℝ)+1 ≤ 2^B := fun i hi => (power i).trans (hup i hi)
  have b : (1:ℝ)+d ≤ 2^B := by linarith [all d hd]
  have e : (2:ℝ)*2^(n+1)+1 ≤ 2^(B+3) := by
    rw [pow_succ,pow_add]
    linarith [hup n hn,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=B)]
  rw [← one_add_mul,loss,← mul_assoc,← mul_assoc,← mul_div_assoc,div_le_iff₀ (by exact_mod_cast grid_pos B),one_mul]
  calc
    _ ≤ (2:ℝ)^B * 2^B * (2^B * 2^B * 2^B) * 2^(B+3) := by
      have := hup k hk
      have := hup r hr
      gcongr
    _ ≤ _ := by
      simp only [grid,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      omega

lemma jitter_tail (hk : k ≤ B) (hr : r ≤ B) :
    2^r * (2^k * ((2*precision B+1)/grid B)) ≤ 1 := by
  have he : 2*precision B+1 ≤ 2^(B+4) := by
    unfold precision
    rw [pow_add,pow_add]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=B)]
  rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (by exact_mod_cast grid_pos B),one_mul]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  simp only [grid,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  omega

end
end Astra.Finite
