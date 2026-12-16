import Potential

namespace Iso
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def pairs (n : ℕ) : ℝ := (n:ℝ)^2 - n

theorem first (s : Finset (V I)) (t : ℕ) :
    after s t (fun k => (k:ℝ)) = s.card / (2:ℝ)^t := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [after_succ]
    simp_rw [ih, div_eq_mul_inv, D.right, cut_mean, pow_succ]
    ring

theorem second (s : Finset (V I)) (t : ℕ) :
    after s t pairs = pairs s.card / ((2:ℝ)^t)^2 := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [after_succ]
    simp_rw [ih, div_eq_mul_inv, D.right]
    unfold pairs
    rw [D.sub,cut_square,cut_mean,pow_succ]
    ring

theorem empty_bound (s : Finset (V I)) (t : ℕ) {u : ℝ}
    (hu : 0 < u) (h : u ≤ s.card / (2:ℝ)^t) :
    after s t (fun n => bit (n=0)) ≤ 1/u := by
  set v : ℝ := s.card / (2:ℝ)^t with he
  have hv := hu.trans_le h
  have hp (k : ℕ) : v^2 * bit (k=0) ≤ pairs k + (1-2*v) * k + v^2 := by
    by_cases hz : k = 0
    · simp [hz,pairs]
    · rw [bit_zero hz,mul_zero,pairs]
      linarith [sq_nonneg ((k:ℝ)-v)]
  have hs : v^2 * after s t (fun n => bit (n=0)) ≤
      after s t pairs + (1-2*v) * after s t (fun n => (n:ℝ)) + v^2 := by
    have hh := ((rowLaw I).vec t).mono
      (fun r : Fin t → Row I => hp (slice s r).card)
    simp only [D.add, D.mul, D.const] at hh
    exact hh
  rw [first,second,← he] at hs
  have hl : pairs s.card / ((2:ℝ)^t)^2 ≤ v^2 := by
    rw [he, div_pow]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  apply le_trans _ (one_div_le_one_div_of_le hu h)
  apply (le_div_iff₀ hv).mpr
  apply le_of_mul_le_mul_left _ hv
  nlinarith only [hs,hl]

theorem singleton_lower (s : Finset (V I)) (t : ℕ)
    (hl : 1/4 ≤ s.card / (2:ℝ)^t) (hu : s.card / (2:ℝ)^t ≤ 1/2) :
    1/8 ≤ after s t (fun k => bit (k=1)) := by
  have hp (k : ℕ) : (k:ℝ) - pairs k ≤ bit (k=1) := by
    rcases (show k=0 ∨ k=1 ∨ 2 ≤ k by omega) with hz|ho|hh
    · norm_num [hz,pairs]
    · norm_num [ho,pairs]
    · have h : (2:ℝ) ≤ k := by exact_mod_cast hh
      unfold pairs
      nlinarith [(bit_bounds (k=1)).1]
  have hs := ((rowLaw I).vec t).mono (fun r : Fin t → Row I => hp (slice s r).card)
  rw [D.sub] at hs
  apply le_trans _ hs
  change _ ≤ after s t (fun n => (n:ℝ)) - after s t pairs
  rw [first,second]
  have hv : pairs s.card / ((2:ℝ)^t)^2 ≤ (s.card / (2:ℝ)^t)^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  nlinarith

theorem good_length (s : Finset (V I)) (h : s.Nonempty) :
    ∃ t ≤ Fintype.card I + 1, 1/8 ≤ after s t (fun k => bit (k=1)) := by
  classical
  have hcard : s.card ≤ 2^Fintype.card I := by
    simpa [V,Fintype.card_fun] using card_le_univ s
  have upper : 2*s.card ≤ 2^(Fintype.card I+1) := by
    rw [pow_succ]; omega
  have hall : ∃ t, 2*s.card ≤ 2^t := ⟨_,upper⟩
  let t := Nat.find hall
  have ht : 2*s.card ≤ 2^t := Nat.find_spec hall
  have hp := card_pos.mpr h
  have hz : t ≠ 0 := by intro he; rw [he,pow_zero] at ht; omega
  have hm : ¬ 2*s.card ≤ 2^(t-1) := Nat.find_min hall (show t-1<t by omega)
  have he : 2^t ≤ 4*s.card := by
    have heq : (2:ℕ)^t = 2^(t-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  refine ⟨t,Nat.find_min' hall upper,singleton_lower _ _ ?_ ?_⟩
  · have hb : (2:ℝ)^t ≤ 4*s.card := by exact_mod_cast he
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  · have hb : 2*(s.card:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast ht
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end
end Iso
