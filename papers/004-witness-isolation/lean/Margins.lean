import IsolationList

namespace Iso
noncomputable section

def bits (n : ℕ) := 1+n*(n+1)
def samples (k t N : ℕ) := (bits N+1)*((k*t)*(k*t))
def testScale (k t N : ℕ) := k*t*samples k t N

theorem inverse_scale (s : ℕ) (h : 0 < s) : 0 < (1:ℝ)/s ∧ (1:ℝ)/s ≤ 1 := by
  have he : (1:ℝ) ≤ s := by exact_mod_cast h
  exact ⟨by positivity,div_le_self (by norm_num) he⟩

private theorem reserve {C k t n : ℝ} (hk : 10 ≤ k) (ht : 0 < t)
    (hn : 0 < n) (hn' : n*k ≤ t*(k+1)) (hC : 1+10/k ≤ C) :
    (1+1/k)/t + 5*(1/(k*t)) ≤ C/n*(1-1/k) := by
  have hk' : 0 < k := by linarith
  have hd : (1+10/k) * k ≤ C*k := mul_le_mul_of_nonneg_right hC hk'.le
  have hc : k+10 ≤ C*k := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ hk'.ne'] at hd
    exact hd
  have ha := mul_le_mul_of_nonneg_right hn' (show 0 ≤ k+6 by linarith)
  have he : (k+1)*(k+6) ≤ (k+10)*(k-1) := by nlinarith
  have hb := mul_le_mul_of_nonneg_right hc (show 0 ≤ k-1 by linarith)
  have hi := mul_le_mul_of_nonneg_left (he.trans hb) ht.le
  have hfinal : (k+6)*n ≤ C*t*(k-1) := by
    apply le_of_mul_le_mul_left _ hk'
    linarith only [ha,hi]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [ha,hi]

private theorem account {b m τ η μ v : ℝ}
    (ht : 0 < τ) (hm : 0 < m) (hb : b < m*τ^2)
    (he : m*η = τ) (hv : μ+5*τ ≤ v) :
    b + m*(τ*μ+τ^2) + τ*(m*(m*(2*η))) < τ*(m*v) := by
  have ha := mul_le_mul_of_nonneg_left hv (mul_pos ht hm).le
  rw [show m*(2*η) = 2*τ by linarith only [he]]
  linarith only [ha,hb,mul_pos hm (sq_pos_of_pos ht)]

theorem gap_ok {C : ℝ} {k t n N : ℕ} (hk : 10 ≤ k) (ht : 0 < t)
    (hn : 0 < n) (hn' : n*k ≤ t*(k+1)) (hm : n ≤ N)
    (hC : 1+10/(k:ℝ) ≤ C) :
    let τ := (1:ℝ)/(k*t:ℕ)
    let m := samples k t N
    let η := (1:ℝ)/testScale k t N
    (bits n:ℝ) + (m:ℝ)*(τ*((1+1/(k:ℝ))/t)+τ^2) + τ*(m*(m*(2*η))) <
      τ*(m*(C / n * (1-1/(k:ℝ)))) := by
  have hk' : 0 < k := by omega
  have hkt := Nat.mul_pos hk' ht
  have hs : 0 < samples k t N := by unfold samples; positivity
  apply account (inverse_scale _ hkt).1 (by positivity)
  · have hh : bits n ≤ bits N :=
      Nat.add_le_add_left (Nat.mul_le_mul hm (Nat.add_le_add_right hm 1)) _
    exact lt_of_le_of_lt (by exact_mod_cast hh) (repeat_bound (bits N) _ hkt)
  · unfold testScale
    rw [Nat.cast_mul]
    field_simp
    ring
  · rw [Nat.cast_mul]
    apply reserve (by exact_mod_cast hk) (by exact_mod_cast ht)
      (by exact_mod_cast hn) _ hC
    exact_mod_cast hn'

end
end Iso
