import Agreement.Minimum
import Agreement.Illustrations
import Agreement.WorkerExponent

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {ρ : ℝ}

/-- The two elementary cases discharge the entire external premise. -/
theorem elementary_case (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (h : finrank F K ≤ 18 ∨ 2*finrank F K-1 ≤ Fintype.card F) :
    CitedMultiplication F K := by
  intro hi lo
  omega

def widths (F : Type) [Field F] [Fintype F] (n : ℕ) (ρ : ℝ) : Set ℕ :=
  {w | ∃ P : Predictor F (Mat F n) n w, ρ ≤ (randomMat F n).success (randomMat F n)
    (fun A X => P.eval A X = A*X)}

theorem minimum_width (F : Type) [Field F] [Fintype F] (n : ℕ)
    (hn : 96 ≤ n) (hp : 0 < ρ) (h : ρ ≤ 1) (budget : cost F ρ ≤ (n:ℝ)^2/1024) :
    ∃ w, IsLeast (widths F n ρ) w ∧ w ≤ ordinaryRank F n ∧
      (ordinaryRank F n:ℝ) ≤ 24000*cost F ρ*w := by
  obtain ⟨P,ep⟩ := exact_predictor F n
  have e : ordinaryRank F n ∈ widths F n ρ := by
    refine ⟨P,?_⟩
    simpa [Law.success,ep,Law.total] using h
  let w := sInf (widths F n ρ)
  have mem : w ∈ widths F n ρ := Nat.sInf_mem ⟨_,e⟩
  refine ⟨w,⟨mem,fun _ h' => Nat.sInf_le h'⟩,Nat.sInf_le e,?_⟩
  obtain ⟨H,win⟩ := mem
  exact (uniform_inputs H hn hp win budget).2

def binaryCost (ρ : ℝ) := max 1 (Real.logb 2 (4/ρ))

/-- The lower threshold for n and the loss factor depend only on success. -/
theorem fixed_success (hp : 0 < ρ) (h : ρ ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (F : Type) [Field F] [Fintype F],
      96 ≤ n ∧ cost F ρ ≤ (n:ℝ)^2/1024 ∧ cost F ρ ≤ binaryCost ρ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1024*binaryCost ρ)
  refine ⟨max 96 m,?_⟩
  intro n hn F _ _
  have hn' : 96 ≤ n := (le_max_left 96 m).trans hn
  have en : (96:ℝ) ≤ n := by exact_mod_cast hn'
  have h2 : (2:ℝ) ≤ Q F := by
    unfold Q
    exact_mod_cast Fintype.one_lt_card (α:=F)
  have hq : 1 < Q F := by linarith
  have c : cost F ρ ≤ binaryCost ρ := by
    apply max_le_max le_rfl
    unfold Real.logb
    apply div_le_div_of_nonneg_left (Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith)))
      (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) h2)
  have mn : (m:ℝ) ≤ n := by exact_mod_cast (le_max_right 96 m).trans hn
  exact ⟨hn',c.trans (by nlinarith),c⟩

theorem scalar_rank (F : Type) [Field F] : ordinaryRank F 1 = 1 := by
  apply Nat.le_antisymm _ (rank_pos F (by decide))
  simpa using rank_power F 1 0
end
end Agreement
