import Draws

/-! A direct finite replacement for using minimax followed by sampling. -/
namespace Iso
open Finset Real
noncomputable section

variable {X C : Type} [Fintype X]

private theorem weighted_step [Nonempty X] (cost : C → X → ℝ)
    (bound : ∀ c x, |cost c x| ≤ 1) {η : ℝ} (hp : 0 < η) (hs : η ≤ 1)
    (weak : ∀ p : D X, ∃ c, p.E (cost c) ≤ -2*η)
    (w : X → ℝ) (hw : ∀ x, 0 < w x) :
    ∃ c, ∑ x, w x * exp (η * cost c x) ≤ (∑ x, w x) * exp (-η^2) := by
  let z := ∑ x, w x
  have hz : 0 < z := sum_pos (fun i _ => hw i) univ_nonempty
  have hnorm : ∑ x, z⁻¹ * w x = 1 := by rw [← mul_sum, inv_mul_cancel₀ hz.ne']
  let p := D.weighted univ (fun x => z⁻¹ * w x)
    (fun x _ => mul_nonneg (inv_nonneg.mpr hz.le) (hw x).le) hnorm
  obtain ⟨c,hc⟩ := weak p
  have h := moment p (cost c) hp.le hs (bound c) hc
  change ∑ x, z⁻¹ * w x * exp (η * cost c x) ≤ _ at h
  simp_rw [mul_assoc, ← mul_sum] at h
  rw [show η * (-2 * η) + η^2 = -η^2 by ring] at h
  exact ⟨c,(inv_mul_le_iff₀ hz).mp h⟩

private theorem boost_aux [Nonempty X] (cost : C → X → ℝ)
    (bound : ∀ c x, |cost c x| ≤ 1) {η : ℝ} (hp : 0 < η) (hs : η ≤ 1)
    (weak : ∀ p : D X, ∃ c, p.E (cost c) ≤ -2*η) (t : ℕ) :
    ∃ cs : Fin t → C, ∑ x, exp (η * ∑ i, cost (cs i) x) ≤
      (Fintype.card X:ℝ) * exp (t * (-η^2)) := by
  induction t with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ t ih =>
    obtain ⟨cs,hcs⟩ := ih
    let w (x:X) := exp (η * ∑ i, cost (cs i) x)
    obtain ⟨c,hc⟩ := weighted_step cost bound hp hs weak w (fun x => exp_pos _)
    refine ⟨Fin.cons c cs, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    rw [add_mul, one_mul, exp_add, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcs (exp_pos _).le)
    apply le_trans _ hc
    exact le_of_eq (sum_congr rfl fun x _ => by
      unfold w
      rw [mul_add, exp_add, mul_comm])

/-- Under any reweighting, one test has a bias. A short sequence of tests
then has strictly negative cumulative cost at every point. -/
theorem boost [Nonempty C] {b t : ℕ} (hcard : Fintype.card X ≤ 2^b)
    (cost : C → X → ℝ) (bound : ∀ c x, |cost c x| ≤ 1)
    {η : ℝ} (hp : 0 < η) (hs : η ≤ 1) (ht : b < (t:ℝ) * η^2)
    (weak : ∀ p : D X, ∃ c, p.E (cost c) ≤ -2*η) :
    ∃ cs : Fin t → C, ∀ x, ∑ i, cost (cs i) x < 0 := by
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨fun _ => Classical.arbitrary _, fun x => isEmptyElim x⟩
  | inr he =>
    obtain ⟨cs,hcs⟩ := boost_aux cost bound hp hs weak t
    refine ⟨cs, fun x => ?_⟩
    have hc : (Fintype.card X:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hcard
    have h := hcs.trans (mul_le_mul_of_nonneg_right (hc.trans (exp_bits b)) (exp_pos _).le)
    rw [← exp_add] at h
    have ha := single_le_sum (f:=fun y => exp (η * ∑ i, cost (cs i) y))
      (s:=univ) (fun _ _ => (exp_pos _).le) (mem_univ x)
    have hneg := Real.exp_le_exp.mp (ha.trans h)
    exact neg_of_mul_neg_right (by linarith : η * (∑ i, cost (cs i) x) < 0) hp.le

end
end Iso
