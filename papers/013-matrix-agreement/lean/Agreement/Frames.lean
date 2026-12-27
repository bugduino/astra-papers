import Agreement.KernelCount

/-! Full-rank densities including the small fields. -/
namespace Agreement
noncomputable section
open Finset Module
open scoped Classical

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Finite V]
  {n t : ℕ}

private theorem first_factors {q : ℕ} (hq : 2 ≤ q) (hk : t ≤ n) :
    (q^n-q^t)*(q^n)^t ≤ q^n * ∏ i ∈ range t, (q^n-q^i) := by
  induction t with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    rw [prod_range_succ,← mul_assoc,pow_succ (q^n)]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h)
    have hq' : 2*(q^k) ≤ q^(k+1) := by rw [pow_succ',mul_comm 2]; rw [mul_comm (q^k)]; gcongr
    have hh : q^(k+1) ≤ q^n := Nat.pow_le_pow_right (by omega) hk
    have hh' : q^k ≤ q^n := by omega
    have e : (q^n-q^(k+1))*q^n ≤ (q^n-q^k)*(q^n-q^k) := by
      zify [hh,hh']
      nlinarith only [sq_nonneg ((q:ℤ)^k), mul_le_mul_of_nonneg_right
        (show 2*(q:ℤ)^k ≤ (q:ℤ)^(k+1) by exact_mod_cast hq') (show 0 ≤ (q:ℤ)^n by positivity)]
    convert Nat.mul_le_mul_right ((q^n)^k) e using 1 <;> ring

theorem frame_estimate {q : ℕ} (hq : 2 ≤ q) (hk : t ≤ n) :
    q^(n*t) ≤ 4 * ∏ i : Fin t, (q^n-q^i.val) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => q^n-q^i),pow_mul]
  cases t with
  | zero => simp
  | succ k =>
    have hh : q^k*2 ≤ q^n := by
      calc
        _ ≤ q^k*q := Nat.mul_le_mul_left _ hq
        _ = q^(k+1) := (pow_succ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hk
    have hh' : q^n ≤ 2*(q^n-q^k) := by omega
    have ff := first_factors hq (show k ≤ n by omega)
    have prefixBound : (q^n)^k ≤ 2 * ∏ i ∈ range k, (q^n-q^i) := by
      apply le_of_mul_le_mul_left _ (show 0 < q^n by exact pow_pos (by omega) _)
      calc
        _ ≤ (2*(q^n-q^k))*(q^n)^k := Nat.mul_le_mul_right _ hh'
        _ = 2*((q^n-q^k)*(q^n)^k) := mul_assoc _ _ _
        _ ≤ 2*(q^n * ∏ i ∈ range k, (q^n-q^i)) := Nat.mul_le_mul_left _ ff
        _ = _ := by ring
    rw [prod_range_succ,pow_succ]
    convert Nat.mul_le_mul prefixBound hh' using 1
    ring

theorem frames (ht : t ≤ finrank F V) :
    (Fintype.card F)^(finrank F V*t) ≤
    4 * Nat.card {v : Fin t → V // LinearIndependent F v} := by
  rw [card_linearIndependent ht]
  exact frame_estimate Fintype.one_lt_card ht

theorem units_bound (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (Fintype.card F)^(n*n) ≤ 4 * Nat.card ((Mat F n)ˣ) := by
  rw [Matrix.card_GL_field]
  exact frame_estimate Fintype.one_lt_card le_rfl

end
end Agreement
