import Agreement.KernelCount
import Agreement.Weights

namespace Agreement
noncomputable section
open Module Finset
open scoped Classical

variable {F I : Type} [Field F] [Fintype F] [Fintype I] {n t : ℕ} {a s ρ h k : ℝ}

def Q (F : Type) [Fintype F] : ℝ := Fintype.card F
theorem field_gt (F : Type) [Field F] [Fintype F] : 1 < Q F := by
  unfold Q
  exact_mod_cast Fintype.one_lt_card (α := F)

def cost (F : Type) [Fintype F] (ρ : ℝ) := max 1 (Real.logb (Q F) (4/ρ))

theorem cost_bound (F : Type) [Field F] [Fintype F] (hp : 0 < ρ) :
    Q F ^ (-cost F ρ) ≤ ρ/4 := by
  have hq := field_gt F
  calc
    _ ≤ Q F ^ (-Real.logb (Q F) (4/ρ)) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg (le_max_right _ _))
    _ = _ := by
      rw [Real.rpow_neg (by linarith : 0 ≤ Q F),
        Real.rpow_logb (by linarith : 0 < Q F) hq.ne' (by positivity), inv_div]

theorem mass_bound (F : Type) [Field F] [Fintype F] {p : Law I} {m : ℝ}
    (cap : ∀ i, p.wt i ≤ Q F ^ (-m)) (S : Finset I) (b c : ℕ)
    (cnt : S.card * (Fintype.card F)^b ≤ (Fintype.card F)^c) :
    p.prob S ≤ Q F ^ ((c:ℝ) - b - m) := by
  have hq := field_gt F
  have hq' : 0 < Q F := by linarith
  have hc : (S.card:ℝ) * (Q F)^b ≤ Q F ^ c := by unfold Q; exact_mod_cast cnt
  have ht : (S.card:ℝ) ≤ Q F ^ ((c:ℝ) - b) := by
    rw [Real.rpow_sub hq', Real.rpow_natCast, Real.rpow_natCast]
    exact (le_div_iff₀ (by positivity)).mpr hc
  rw [sub_eq_add_neg,Real.rpow_add hq']
  exact (p.cap cap S).trans (mul_le_mul_of_nonneg_right ht (by positivity))

theorem exceptional (p : Law (Mat F n)) (B : Mat F n)
    (cap : ∀ A, p.wt A ≤ Q F ^ (-(h*n*n)))
    (hs : 96 ≤ s*n) (hs' : s ≤ 1) (hh : 1-s^2/128 ≤ h)
    (budget : a ≤ s^2*n*n/1024) (ha : Q F ^ (-a) ≤ ρ/4) :
    p.prob (univ.filter fun A => s*n/2 < (nullity (A-B):ℝ)) < ρ/4 := by
  let t := ⌈s*n/2⌉₊
  have ht : s*n/2 ≤ (t:ℝ) := Nat.le_ceil _
  have hn : s*n ≤ (n:ℝ) := by simpa using mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have ht' : t ≤ n := Nat.ceil_le.mpr (by linarith)
  let S := univ.filter (fun A : Mat F n => s*n/2 < (nullity (A-B):ℝ))
  have hc : S.card ≤ #{A : Mat F n | t ≤ nullity A} := by
    refine card_le_card_of_injOn (fun A => A-B) ?_ ?_
    · intro A hA
      exact mem_filter.mpr ⟨mem_univ _, Nat.ceil_le.mpr ((mem_filter.mp hA).2.le)⟩
    · exact fun _ _ _ _ e => sub_left_inj.mp e
  have hm := mass_bound F cap S ((t-1)*t) (n*n)
    ((Nat.mul_le_mul_right _ hc).trans (large_kernels F ht'))
  refine hm.trans_lt (lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt (field_gt F) ?_) ha)
  have hn' : 1 ≤ t := by exact_mod_cast (show (1:ℝ) ≤ t by linarith)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hn',Nat.cast_one]
  have e : (s*n/2-1)*(s*n/2) ≤ ((t:ℝ)-1)*t :=
    mul_le_mul (by linarith) ht (by linarith) (by linarith)
  have g : 96 ≤ s*(n:ℝ) := hs
  have he := mul_le_mul_of_nonneg_right hh (sq_nonneg (n:ℝ))
  nlinarith only [budget, e,he,g,sq_nonneg (s*n-96)]

theorem frequent_pair (p : Law (Mat F n)) (q : Law I)
    (H : Mat F n → I → Prop) (hp : 0 < ρ) (win : ρ ≤ p.success q H)
    (cap : ∀ A, p.wt A ≤ Q F ^ (-(h*n*n)))
    (hs : 96 ≤ s*n) (hs' : s ≤ 1) (hh : 1-s^2/128 ≤ h)
    (budget : a ≤ s^2*n*n/1024) (ha : Q F ^ (-a) ≤ ρ/4) :
    ∃ (A B : Mat F n) (T : Finset I), (nullity (A-B):ℝ) ≤ s*n/2 ∧
      Q F ^ (-(3*a)) ≤ q.prob T ∧ ∀ x ∈ T, H A x ∧ H B x := by
  obtain ⟨B,S,hs0,hs1⟩ := p.reference q H hp win
  have hs2 : 0 < q.prob S := lt_of_lt_of_le (by positivity) hs0
  have hm := p.good_mass q H S hp hs2 (fun j hj => (hs1 j hj).2)
  have he := exceptional p B cap hs hs' hh budget ha
  have hns := mt (@Law.mono _ _ p _ _) (not_le_of_gt (he.trans_le hm))
  obtain ⟨A,hA,hB⟩ := not_subset.mp hns
  refine ⟨A,B,S.filter (H A),le_of_not_gt (fun h => hB (mem_filter.mpr ⟨mem_univ _,h⟩)),?_,?_⟩
  · have hq := field_gt F
    have pq : 0 < Q F := by linarith
    have low : Q F ^ (-a) ≤ ρ/2 := by linarith
    have sq' := (pow_le_pow_left₀ (by positivity) low 2).trans hs0
    rw [show -(3*a) = -a * (2:ℕ) + (-a) by norm_num; ring,
      Real.rpow_add pq,Real.rpow_mul_natCast pq.le]
    exact (mul_le_mul sq' ha (by positivity) hs2.le).trans (mem_filter.mp hA).2
  · intro j hj
    exact ⟨(mem_filter.mp hj).2, (hs1 j (mem_filter.mp hj).1).1⟩
end
end Agreement
