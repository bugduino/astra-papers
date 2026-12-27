import Agreement.UnionBound
import Agreement.Stratum

namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F : Type} [Field F] [Fintype F] {n j : ℕ}

theorem simultaneous (W : Submodule F (Mat F n)) (hn : 0 < (n:ℝ))
    {α : ℝ} (hd : (finrank F W:ℝ) ≤ (1-α)*n*n)
    (hj : 3 ≤ ((j:ℝ)*α-2)*n-7*j) :
    ∃ p : Fin j → UnitsPair F n, ∀ Z : Mat F n, (∀ i, move (p i) Z ∈ W) → Z = 0 := by
  let G := UnitsPair F n
  let bad (Z : Mat F n) := univ.filter (fun p : Fin j → G => ∀ i, move (p i) Z ∈ W)
  have hq : 2 ≤ Q F := by
    unfold Q
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have pq : 0 < Q F := by linarith
  have cnt (Z : Mat F n) (hz : Z ≠ 0) :
      Q F^(2*Z.rank*n) * (bad Z).card ≤ (Fintype.card (Fin j → G):ℝ)*(1/2:ℝ)^Z.rank := by
    let r := Z.rank
    let K := 64*((r:ℝ)+1) * Q F ^ ((r:ℝ)*finrank F W/n-r*n)
    have h := pow_le_pow_left₀ (by positivity) (move_bound W hn Z rfl) j
    have e : Q F ^ (2*r*n)*K^j ≤ (1/2:ℝ)^r := power_estimate hq hn (rank_positive hz) hd hj
    unfold bad
    rw [repetitions (fun p : UnitsPair F n => move p Z ∈ W) j,Fintype.card_fun,
      Fintype.card_fin,Nat.cast_pow,Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
    rw [mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left e (by positivity)
  obtain ⟨p,hp⟩ := avoid bad cnt
  exact ⟨p,fun Z hZ => hp Z (mem_filter.mpr ⟨mem_univ _,hZ⟩)⟩
end
end Agreement
