import PackedReport
namespace Astra.Finite.Packed
noncomputable section
open Classical Real Bank
variable {i L C A : ℕ} {u z : ℝ}
def beta : ℝ := Real.log 27 / Real.log 48
def Fits (C L i : ℕ) := 2^100 ≤ i ∧ 0 < L ∧ M i + 3*total C i ≤ 2*L ∧
  2*CNF.need L (total C i) ≤ L
def index (C L : ℕ) := Nat.findGreatest (Fits C L) (2*L)
lemma powers (L : ℕ) (u z : ℝ) (hu : u < alpha) (hz : z < beta)
    (hi : log ((5*L+1:ℕ):ℝ)*max 0 (max (u/log 108) (z/log 27)) ≤ ((504*i:ℕ):ℝ)) :
    ((5*L+1:ℕ):ℝ)^u ≤ (108:ℝ)^(504*i) ∧ ((5*L+1:ℕ):ℝ)^z ≤ (27:ℝ)^(504*i) := by
  let M := (5*L+1:ℕ)
  let t := max 0 (max (u/log 108) (z/log 27))
  have p (v a : ℝ) (hv : v/log a ≤ t) (ha : 1 < a) : (M:ℝ)^v ≤ a^(504*i) := by
    have e := (mul_le_mul_of_nonneg_left hv (log_natCast_nonneg M)).trans hi
    rw [← mul_div_assoc,div_le_iff₀ (Real.log_pos ha)] at e
    rw [rpow_def_of_pos (by unfold M; positivity),← exp_log (by positivity : 0 < a^(504*i)),
      exp_le_exp,log_pow]
    exact e
  exact ⟨p _ _ ((le_max_left _ _).trans (le_max_right _ _)) (by norm_num),
    p _ _ ((le_max_right _ _).trans (le_max_right _ _)) (by norm_num)⟩

lemma fit (C : ℕ) (hi : 2^100 ≤ i) (hp : 0 < L) (hb : 1 ≤ A)
    (hw : CNF.width L ≤ A*(504*i)) (hw' : CNF.width (4*L) ≤ A*(504*i))
    (lim : 64*A*(504*i)*(4*price C*(504*i)^180*48^(504*i)) ≤ 5*L+1) :
    M i + 3*total C i ≤ 2*L ∧ 2*CNF.need L (total C i) ≤ L := by
  let Z := A*(504*i)
  have hm : 1 ≤ Z := Nat.mul_pos hb (by omega)
  have e : 256*Z*(1 + M i + total C i) ≤ 5*L+1 := by
    refine le_trans (Nat.mul_le_mul_left _ (cost hi C)) (le_trans ?_ lim)
    rw [show 256*Z = 64*A*(504*i)*4 by unfold Z; ring,load,n,v,← pow_mul (4:ℕ),
      mul_comm (504*i) 2,pow_mul 4,← mul_pow]
    rw [mul_assoc (64*A*(504*i)) 4, ← mul_assoc 4, ← mul_assoc 4]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  have f := Nat.le_mul_of_pos_left (1+M i+total C i) hm
  change CNF.width L ≤ Z at hw
  change CNF.width (4*L) ≤ Z at hw'
  have h1 := Nat.mul_le_mul_left (total C i) hw'
  unfold CNF.need CNF.front CNF.stride
  constructor <;> nlinarith only [hp,e,f,hw,hw',h1,hm,Nat.zero_le (M i),Nat.zero_le (Z*M i),Nat.zero_le (total C i)]

lemma choose (C : ℕ) (hu : u < alpha) (hz : z < beta) :
    ∃ L₀, ∀ L ≥ L₀, let i := index C L
      Fits C L i ∧ ((5*L+1:ℕ):ℝ)^u ≤ ((n i * r i : ℕ):ℝ) ∧
        ((5*L+1:ℕ):ℝ)^z ≤ ((n i^3:ℕ):ℝ) := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 48)
  have eu : u/log 108 < 1 / log 48 := by
    rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) p,one_mul]
    exact (lt_div_iff₀ p).mp hu
  have ez : z/log 27 < 1 / log 48 := by
    rw [div_lt_div_iff₀ (Real.log_pos (by norm_num)) p,one_mul]
    exact (lt_div_iff₀ p).mp hz
  obtain ⟨L₀,hL⟩ := choose_scale (le_max_left _ _) (max_lt (by positivity) (max_lt eu ez)) (4*price C)
  refine ⟨L₀,fun L h => ?_⟩
  obtain ⟨i,hp,hi,huv,A,hb,hw,hw',lim⟩ := hL L h
  obtain ⟨ha,hb'⟩ := fit C hi hp hb hw hw' lim
  have fit' : Fits C L i := ⟨hi,hp,ha,hb'⟩
  have low : i ≤ 2*L := by
    have := meter hi
    have := Nat.le_self_pow (by decide : 8 ≠ 0) i
    have hm := Nat.le_mul_of_pos_right (i^8) (Nat.mul_pos (pow_pos (np i) 2) (vp i))
    have hh := (meter hi).1
    unfold s at hh
    rw [mul_assoc (i^8)] at hh
    omega
  have he : i ≤ index C L := Nat.le_findGreatest (P:=Fits C L) low fit'
  have hf : Fits C L (index C L) := Nat.findGreatest_spec low fit'
  let j := index C L
  have hj : 0 < j := by unfold j; omega
  have hh : ((504*i:ℕ):ℝ) ≤ ((504*j:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_left 504 he
  obtain ⟨e,f⟩ := powers L u z hu hz (huv.trans hh)
  have hv : 36^(504*j) ≤ s j := by
    rw [s,n,v,← pow_mul (3:ℕ),mul_comm (504*j) 2,pow_mul 3,mul_assoc,← mul_pow]
    exact Nat.le_mul_of_pos_left _ (pow_pos hj _)
  have hq : 108^(504*j) ≤ n j * r j := by
    rw [r,n,show (108:ℕ) = 3*36 by decide,mul_pow]
    exact Nat.mul_le_mul_left _ (hv.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have ht : 27^(504*j) = n j^3 := by
    rw [n,show (27:ℕ) = 3^3 by decide, ←pow_mul, ←pow_mul, mul_comm 3]
  exact ⟨hf,e.trans (by exact_mod_cast hq),f.trans (by exact_mod_cast ht.le)⟩

#print axioms choose
end
end Astra.Finite.Packed
