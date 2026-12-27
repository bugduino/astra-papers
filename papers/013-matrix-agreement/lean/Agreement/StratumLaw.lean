import Agreement.Stratum

namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F : Type} [Field F] [Fintype F] {n r : ℕ}

omit [Fintype F] in
theorem move_rank (p : UnitsPair F n) (Z : Mat F n) : (move p Z).rank = Z.rank := by
  have he : IsUnit p.2.valᵀ := (Matrix.isUnit_transpose _).mpr p.2.isUnit
  rw [move,Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp he),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp p.1.isUnit)]

omit [Fintype F] in
theorem move_inverse (p : UnitsPair F n) (Z : Mat F n) : move p (move p⁻¹ Z) = Z := by
  change p.1.val * ((p.1⁻¹).val * Z * (p.2⁻¹).valᵀ) * p.2.valᵀ = Z
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.transpose_mul,← Units.val_mul,
    mul_inv_cancel,Units.val_one,Matrix.transpose_one,Matrix.mul_one,← Matrix.mul_assoc,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_mul]

/-- Lemma 4.1 as the proportion in the entire rank stratum. -/
theorem rank_stratum (W : Submodule F (Mat F n)) (hn : 0 < (n:ℝ)) (r : ℕ)
    (h : ℕ) (codim : finrank F W + h = n*n) :
    (#{Z : Mat F n | Z.rank = r ∧ Z ∈ W} : ℝ) / #{Z : Mat F n | Z.rank = r} ≤
      64*((r:ℝ)+1) * Q F ^ (-((r:ℝ)*h/n)) := by
  let S := univ.filter (fun Z : Mat F n => Z.rank = r)
  let T := S.filter (fun Z => Z ∈ W)
  let b := 64*((r:ℝ)+1) * Q F ^ (-((r:ℝ)*h/n))
  let G := UnitsPair F n
  have pq : 0 < Q F := lt_trans zero_lt_one (field_gt F)
  have he : (r:ℝ)*finrank F W/n-r*n = -((r:ℝ)*h/n) := by
    have d : (finrank F W:ℝ) + h = (n:ℝ)*n := by exact_mod_cast codim
    field_simp
    linarith only [congrArg (fun x => (r:ℝ)*x) d]
  have hl (p : G) : T.card ≤ (S.filter fun Z => move p Z ∈ W).card := by
    apply card_le_card_of_injOn (move p⁻¹)
    · intro Z hZ
      have hh := mem_filter.mp hZ
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(move_rank _ _).trans (mem_filter.mp hh.1).2⟩,
        by rw [move_inverse]; exact hh.2⟩
    · intro X _ Y _ e
      simpa only [move_inverse] using congrArg (move p) e
  have hu (Z : Mat F n) (hz : Z ∈ S) :
      (#{p : G | move p Z ∈ W}:ℝ) ≤ (Fintype.card G:ℝ)*b := by
    have e := move_bound W hn Z (mem_filter.mp hz).2
    rw [he] at e
    exact e
  have cnt : (Fintype.card G:ℝ) * T.card ≤ (Fintype.card G:ℝ) * (S.card*b) := by
    calc
      _ = ∑ _p : G, (T.card:ℝ) := by rw [sum_const,card_univ,nsmul_eq_mul]
      _ ≤ ∑ p : G, ∑ Z ∈ S, if move p Z ∈ W then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro p _
        rw [sum_boole]
        exact_mod_cast hl p
      _ = ∑ Z ∈ S, ∑ p : G, if move p Z ∈ W then (1:ℝ) else 0 := sum_comm
      _ ≤ ∑ _Z ∈ S, (Fintype.card G:ℝ)*b := by
        apply sum_le_sum
        intro Z hz
        rw [sum_boole]
        exact hu Z hz
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  have hcnt := le_of_mul_le_mul_left cnt (by positivity)
  have eq : T = univ.filter (fun Z : Mat F n => Z.rank = r ∧ Z ∈ W) := filter_filter _ _ _
  rw [← eq]
  by_cases z : S.card = 0
  · change (T.card:ℝ) / S.card ≤ b
    rw [z,Nat.cast_zero,div_zero]
    unfold b
    positivity
  · exact (div_le_iff₀' (by exact_mod_cast Nat.pos_of_ne_zero z : (0:ℝ) < S.card)).mpr hcnt

end
end Agreement
