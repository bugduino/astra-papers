import SparseLower

/-! Lower half of Theorem 4.1 with explicit constants. -/
noncomputable section
namespace Sparse
open Finset Real
variable {V Ω : Type*} [Fintype V] [DecidableEq V] {s z : ℝ} {w : ℕ}

theorem floor_bound {n : ℕ} (hw : 0 < w) (hn : 2*w ≤ n) :
    (n : ℝ) ≤ 2*w*((n/w : ℕ) : ℝ) := by
  have hh : n ≤ 2*w*(n/w) := by
    have h := Nat.div_add_mod n w
    have h' := Nat.mod_lt n hw
    rw [mul_assoc]
    omega
  exact_mod_cast hh

theorem error_floor (x : ℝ) (hx : 0 ≤ x) (h1 : x < 1) (m : ℕ) :
    1/2 ≤ 1 - (1-x)^m ∨ m*x/2 ≤ 1 - (1-x)^m := by
  by_cases hh : 1/2 ≤ 1 - (1-x)^m
  · exact Or.inl hh
  right
  have ht : (1+(m:ℝ)*x)*(1-x)^m ≤ 1 := calc
    _ ≤ (1+x)^m*(1-x)^m := mul_le_mul_of_nonneg_right
      (one_add_mul_le_pow (by linarith) _) (pow_nonneg (sub_nonneg.mpr h1.le) _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  have he := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ (1-x)^m by linarith) (show (0:ℝ) ≤ m*x by positivity)
  linarith

theorem scale_floor {n : ℕ} (hw : 0 < w) (hn : 2*w ≤ n) (s : ℝ) :
    (n : ℝ)^(1-s*w) ≤ 2*w*(((n/w : ℕ) : ℝ) * ((n : ℝ)^(-s))^w) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [show 1-s*w = 1+(-s)*(w:ℝ) by ring, rpow_add hpos, rpow_one,
    rpow_mul_natCast hpos.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (floor_bound hw hn) (by positivity)

theorem lower_scale {n : ℕ} (hw : 0 < w) (hn : 2*w ≤ n) (hs : 0 < s) :
    (n:ℝ)^(min 0 (1-s*w)) / (4*w) ≤ 1-(1-((n:ℝ)^(-s))^w)^(n/w) ∧
    (n:ℝ)^(1-s*w) / (2*w) ≤
      -(((n/w : ℕ):ℝ)*log (1-((n:ℝ)^(-s))^w)) / log 2 := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hq := rpow_lt_one_of_one_lt_of_neg hn' (neg_neg_of_pos hs)
  have hp := rpow_pos_of_pos (show (0:ℝ) < n by linarith) (-s)
  have hx := pow_lt_one₀ hp.le hq hw.ne'
  have hsc := scale_floor hw hn s
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < 4*(w:ℝ))]
    rcases error_floor _ (pow_nonneg hp.le w) hx (n/w) with h | h
    · have ha : (n:ℝ)^(min 0 (1-s*w)) ≤ 1 := by
        simpa using rpow_le_rpow_of_exponent_le hn'.le (min_le_left (0:ℝ) (1-s*w))
      have hw' : 1 ≤ (w:ℝ) := by exact_mod_cast hw
      exact ha.trans (by nlinarith)
    · apply (rpow_le_rpow_of_exponent_le hn'.le (min_le_right (0:ℝ) (1-s*w))).trans
      apply hsc.trans
      linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w : (0:ℝ) ≤ w)]
  · have hh : (n:ℝ)^(1-s*w) / (2*w) ≤ (((n/w : ℕ) : ℝ) * ((n : ℝ)^(-s))^w) := by
      rw [div_le_iff₀ (by positivity : 0 < 2*(w:ℝ)),mul_comm _ (2*(w:ℝ))]
      exact hsc
    refine hh.trans ?_
    rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    have hlog := log_le_sub_one_of_pos (sub_pos.mpr hx)
    have hlog2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    have ha := mul_le_mul_of_nonneg_left hlog2
      (show 0 ≤ (((n/w : ℕ) : ℝ) * ((n : ℝ)^(-s))^w) by positivity)
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (n/w) : (0:ℝ) ≤ _)]

/-- The lower bounds are attained simultaneously up to explicit constants.
All joint laws are tested, with no restriction on the dependence of Y and Z. -/
theorem sharp_lower (hz : 1/2 < z) (h1 : z < 1)
    (hw : 0 < w) (hgeo : 1 ≤ geo z w) (hs : 0 < s)
    (hn : 2*w ≤ Fintype.card V) :
    let N := (Fintype.card V : ℝ)
    let q := N ^ (-s)
    ∃ μ : Law (Finset V), LocalCap μ id z ∧
      ∀ (P : Law Ω) (Y Z : Ω → Finset V), (∀ A, P.prob (A ∘ Y) = μ.prob A) →
      ((∀ t, (P.map Z).mass t = Frag.ber q t) →
        N^(min 0 (1-s*w))/(4*w) ≤ P.E (fun i => lost (Y i) (Z i))) ∧
      (P.E (fun i => lost (Y i) (Z i)) = 0 →
        N^(1-s*w)/(2*w) ≤ kl (P.map Z).mass (Frag.ber q) / log 2) := by
  intro N q
  obtain ⟨μ,M,hμ,hM,hsize,havoid⟩ := lower_example V hz h1 hw hgeo
  refine ⟨μ,hμ,fun P Y Z hY => ?_⟩
  have ha : P.prob (avoid Y M) = 1 := (hY (avoid id M)).trans havoid
  have hn' : 1 < N := by
    unfold N
    exact_mod_cast (show 1 < Fintype.card V by omega)
  have hq : 0 < q := rpow_pos_of_pos (by linarith : 0 < N) _
  have hq' : q < 1 := rpow_lt_one_of_one_lt_of_neg hn' (neg_neg_of_pos hs)
  constructor
  · intro hZ
    have h := lower_error hq hq' P Y Z M hM ha hZ
    rw [hsize] at h
    exact (lower_scale hw hn hs).1.trans h
  · intro he
    have h := lower_entropy hq hq' hw P Y Z M hM ha he
    rw [hsize] at h
    exact (lower_scale hw hn hs).2.trans
      (div_le_div_of_nonneg_right h (log_nonneg (by norm_num)))

end Sparse
