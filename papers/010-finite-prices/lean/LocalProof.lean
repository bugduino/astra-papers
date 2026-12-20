import LocalCNF
namespace Astra.Finite.Fixed
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 350000
variable {i B N : ℕ}
set_option exponentiation.threshold 2048

def fit (i N : ℕ) := 4096*Cubic.M i ≤ N
lemma room (h : fit i N) : length i ≤ N ∧ M i ≤ N ∧ Fintype.card (Labels i) ≤ N := by
  unfold fit at h; rw [←Cubic.card] at h
  rw [number]
  unfold M at h
  unfold length M classes; omega

lemma dimension (h : fit i N) : Fintype.card (Domain i N) = N := by
  rw [Fintype.card_sum,amount',Fintype.card_fin]; have := (room h).1; omega

lemma size (h : fit i N) :
    (∑ j, (banned i N j).card) ≤ N*2^16399 := by
  exact (sum_le_card_nsmul _ _ _ (fun j _ => per i N j)).trans
    (by rw [smul_eq_mul,card_univ]; exact Nat.mul_le_mul_right _ (room h).2.2)

abbrev Sims (i N B : ℕ) :=
  Sample (Bits i) (Labels i) (grid (depthCap (Domain i N) B)) (d i)
def base (i N B : ℕ) :=
  (instanceData i).place (bridge i N) (depthCap (Domain i N) B) (d i)
def roll (i N B : ℕ) (u : Fair (Sims i N B)) :=
  point (base i N B) (decode (seeds _ _ _ _) (Radix.enum (Sims i N B)).symm u)

theorem length_bits (h : fit i N) (B : ℕ) :
    bitsFor (Sims i N B) ≤ seedBound N ((B+2)*(2*N+1))+1 := by
  obtain ⟨_,m,labels⟩ := room h
  have width : depthCap (Domain i N) B = (B+2)*(2*N+1) := by rw [depthCap,dimension h]
  have sb := (step_bound i).trans m
  haveI := seeds (Bits i) (Labels i) (depthCap (Domain i N) B) (d i)
  rw [←width]
  apply seed_log
  exact seed_card' (I:=Bits i) (by rw [whole]; exact m) sb labels _
#print axioms length_bits

theorem short (h : fit i N) (B : ℕ) (len : N ≤ B) :
    ∀ x, Short N B (roll i N B x) := by
  obtain ⟨_,m,labels⟩ := room h
  have big := m.trans len
  have bd := expanded (Domain i N) B
  have width : depthCap (Domain i N) B = (B+2)*(2*N+1) := by rw [depthCap,dimension h]
  have sb := (step_bound i).trans m
  have wp := Packed.fixed_high i
  have hn := shift_bound i
  haveI := seeds (Bits i) (Labels i) (depthCap (Domain i N) B) (d i)
  · intro x
    let s := base i N B
    refine short_prices (s.integral_point (Integral.lock (field i N) id _) (decode (seeds _ _ _ _) (Radix.enum (Sims i N B)).symm x)) ?_
    intro j
    have val := s.size_point (instanceData i).bound (grid_pos _) (bridge i N).pins
      (bits:=id) rfl (decode (seeds _ _ _ _) (Radix.enum (Sims i N B)).symm x) j
    have sm : Fintype.card (Labels i) ≤ 2*Fintype.card (Domain i N) := by
      rw [dimension h]; omega
    have hb := width_bound (Domain i N) (Labels i) (d:=d i) (B:=depthCap (Domain i N) B) sm
      (H:=1) (by exact Nat.one_le_pow _ _ (by positivity))
    rw [dimension h,width] at hb
    refine val.trans (le_trans ?_ (pow_le_pow_right₀ (by norm_num)
      ((price_width (by omega) len sb).trans (Nat.le_succ _))))
    rw [width]; exact_mod_cast hb
theorem raw_depth (h : fit i N) (len : N ≤ B) :
    ∀ K, 1 ≤ K → K ≤ tolerance B →
    ∀ f : Fn (Domain i N), ∀ depth leaves, Rational (Domain i N) depth leaves f →
      (depth ≤ 10*r i ∨ leaves ≤ 2^r i) →
      Rate (fun z : Sims i N B => Success (language i N) f K (point (base i N B) z))
        (4/2^r i) := by
  obtain ⟨_,m,labels⟩ := room h
  have big := m.trans len
  have bd := expanded (Domain i N) B
  have width : depthCap (Domain i N) B = (B+2)*(2*N+1) := by rw [depthCap,dimension h]
  have sb := (step_bound i).trans m
  have wp := Packed.fixed_high i
  have hn := shift_bound i
  haveI := seeds (Bits i) (Labels i) (depthCap (Domain i N) B) (d i)
  intro K hk hK f depth leaves c sm
  have t := (instanceData i).transfer (bridge i N) (binary i N) (spaced i) (enough i)
    ((step_bound i).trans (big.trans bd))
  have kk := hK.trans (show tolerance B ≤ tolerance (depthCap (Domain i N) B) from
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) bd))
  have cost := (shift_bound i).trans big
  have result := t.shallow (by omega : r i ≤ depthCap (Domain i N) B)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right cost _))
    (exp_bound i) (report_bound i) (occupancy i) hk kk c sm
  exact result.reindex
#print axioms raw_depth

theorem padded (h : fit i N) (len : N ≤ B) :
    ∀ K, 1 ≤ K → K ≤ tolerance B →
    ∀ f : Fn (Domain i N), ∀ depth leaves, Rational (Domain i N) depth leaves f →
      (depth ≤ 10*r i ∨ leaves ≤ 2^r i) →
      Rate (fun z => Success (language i N) f K (roll i N B z))
        (Real.exp (-(r i/4:ℝ))) := by
  intro K hk hK f depth leaves c sm
  have wp := Packed.fixed_high i
  have result := raw_depth h len K hk hK f depth leaves c sm
  have less : (4:ℝ)/2^r i ≤ 6/2^r i := by gcongr; norm_num
  have main : Rate (fun z : Sims i N B => Success (language i N) f K (point (base i N B) z)) (6/2^r i) := (result.grow less).reindex
  have he := fair_rate (a:=((r i:ℝ)/4)) (X:=Sims i N B) (seeds _ _ _ _) (Radix.enum (Sims i N B)).symm wp (by linarith) main
  exact he
#print axioms padded
end
end Astra.Finite.Fixed
