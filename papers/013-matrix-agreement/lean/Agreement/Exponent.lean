import Agreement.RankProduct
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic

namespace Agreement
noncomputable section
open Filter Finset Module
open scoped Classical Topology
variable {n m : ℕ}

theorem rank_pos (F : Type) [Field F] (hn : 0 < n) : 0 < ordinaryRank F n := by
  by_contra! h
  obtain ⟨l,r,c,e⟩ := exact_at_rank F n
  letI : IsEmpty (Fin (ordinaryRank F n)) := ⟨fun i => (not_lt_of_ge h) (Nat.zero_le _ |>.trans_lt i.isLt)⟩
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have he := e 1 1
  rw [Finset.sum_of_isEmpty,one_mul] at he
  exact one_ne_zero he

theorem rank_power (F : Type) [Field F] (n k : ℕ) :
    ordinaryRank F (n^k) ≤ (ordinaryRank F n)^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    have h := rank_le (scalar_expansion F (Mat F 1))
    rw [dimMat] at h
    norm_num at h
    exact h
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (submultiplicative F _ _).trans (Nat.mul_le_mul_right _ ih)

def rankRatio (F : Type) [Field F] (n : ℕ) :=
  Real.log (ordinaryRank F n) / Real.log n

def exponent (F : Type) [Field F] :=
  sInf (rankRatio F '' {m : ℕ | 2 ≤ m})

theorem exponent_le (F : Type) [Field F] (hn : 2 ≤ n) : exponent F ≤ rankRatio F n := by
  unfold exponent
  refine csInf_le ?_ ⟨n,hn,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  change 2 ≤ k at hk
  unfold rankRatio
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast rank_pos F (show 0 < k by omega)))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))

theorem ratio_pad (F : Type) [Field F] (hn : 2 ≤ n) (hm : 2 ≤ m) :
    rankRatio F n ≤ rankRatio F m + Real.log (ordinaryRank F m) / Real.log n := by
  have an : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
  have am : (1:ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have ln := Real.log_pos an
  have lm := Real.log_pos am
  have rn := rank_pos F (n:=n) (by omega)
  have rm := rank_pos F (n:=m) (by omega)
  let k := ⌈Real.log n / Real.log m⌉₊
  have nk : n ≤ m^k := by
    have le : Real.log n ≤ (k:ℝ) * Real.log m := (div_le_iff₀ lm).mp (Nat.le_ceil _)
    rw [← Real.log_pow] at le
    have h := (Real.log_le_log_iff (by positivity) (by positivity)).mp le
    exact_mod_cast h
  have hu := (monotone_rank F nk).trans (rank_power F _ _)
  have hv := Real.log_le_log (show (0:ℝ) < ordinaryRank F n by exact_mod_cast rn)
    (show (ordinaryRank F n:ℝ) ≤ (ordinaryRank F m:ℝ)^k by exact_mod_cast hu)
  rw [Real.log_pow] at hv
  have h1 : (k:ℝ) ≤ Real.log n / Real.log m + 1 := (Nat.ceil_lt_add_one (div_pos ln lm).le).le
  have h2 := hv.trans (mul_le_mul_of_nonneg_right h1
    (Real.log_nonneg (show (1:ℝ) ≤ ordinaryRank F m by exact_mod_cast rm)))
  unfold rankRatio
  apply (div_le_iff₀ ln).mpr
  convert h2 using 1
  field_simp
  ring

/-- R_F(n) = n^(ω_F+o(1)), stated as convergence of the logarithmic ratio. -/
theorem exponent_limit (F : Type) [Field F] :
    Tendsto (rankRatio F) atTop (𝓝 (exponent F)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact ha.trans_le (exponent_le F hn)
  · intro a ha
    have ne : (rankRatio F '' {m : ℕ | 2 ≤ m}).Nonempty := ⟨_,2,show 2 ≤ (2:ℕ) from le_rfl,rfl⟩
    obtain ⟨_,⟨m,hm,rfl⟩,h⟩ := exists_lt_of_csInf_lt ne ha
    have e : Tendsto (fun n : ℕ => Real.log (ordinaryRank F m) / Real.log n)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hu := e.eventually (gt_mem_nhds (sub_pos.mpr h))
    filter_upwards [hu,eventually_ge_atTop 2] with n hn hn'
    exact (ratio_pad F hn' hm).trans_lt (by linarith)
end
end Agreement
