import SparseSubcube

/-! Polynomial widths for the index gadget. The maximization argument
also works without the upper restriction R < m, although the information
bound is useful only below m. -/
noncomputable section
namespace Sparse.Index
open Finset Real Filter
open scoped Classical
variable {ε b n m : ℝ}

theorem scale (he : 0 < ε) (hb : 0 < b) (hn : 0 < n) (hm : n^ε ≤ m) :
    (n*m)^(b*ε/(1+ε)) ≤ m^b := by
  have hm' := (rpow_pos_of_pos hn ε).trans_le hm
  have h := log_le_log (rpow_pos_of_pos hn ε) hm
  rw [log_rpow hn] at h
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (mul_pos hn hm'),log_rpow hm',log_mul hn.ne' hm'.ne',
    div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1+ε)]
  linarith [mul_le_mul_of_nonneg_left h hb.le]

theorem polynomial (ε b : ℝ) (he : 0 < ε) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^ε ≤ m →
      ∀ R : ℝ, (m:ℝ)^b ≤ R →
      ∀ (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n × Fin m → Bool)),
      X.Nonempty → Y.Nonempty → Conclusion η R X Y := by
  let α := b*ε/(1+ε)
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨z,hz,_,h⟩ := rectangle α ha
  have hh : ∀ᶠ N : ℕ in atTop, Ready N α z := h
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 hh
  refine ⟨logb 2 (2*z),div_pos (log_pos (by linarith)) (log_pos (by norm_num)),?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop N₀] with n hn hn₀
  intro m hm R hR X Y hX hY
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' := (Real.rpow_pos_of_pos hn' ε).trans_le hm
  have hm'' : 0 < m := by exact_mod_cast hm'
  have hn₁ : N₀ ≤ n*m := hn₀.trans (Nat.le_mul_of_pos_right _ hm'')
  exact subcube (hN₀ _ hn₁) hz (Nat.mul_pos hn hm'') (by simp)
    (by simpa using hm') (by rw [Nat.cast_mul]; exact (scale he hb hn' hm).trans hR) hX hY

/-- Theorem 5.2 written out in the notation of the statement. -/
theorem polynomial_widths (ε b : ℝ) (he : 0 < ε) (hb : 0 < b) (_hb' : b < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ)^ε ≤ m →
      ∀ R : ℝ, (m:ℝ)^b ≤ R → R < m →
      ∀ (X : Finset (Fin n → Fin m)) (Y : Finset (Fin n × Fin m → Bool)),
      X.Nonempty → Y.Nonempty →
      ∃ x ∈ X, ∃ Y' ⊆ Y, Y'.Nonempty ∧ ∃ J : Finset (Fin n),
        J.card * logb 2 ((m:ℝ)/R) ≤
          ((n:ℝ)*logb 2 m - logb 2 X.card) +
          logb 2 (1+1/R) / η * ((n:ℝ)*m - logb 2 Y.card) ∧
        ∃ a : Fin n → Bool, ∀ w : Fin n → Bool,
          (∃ y ∈ Y', (fun i => y (i,x i)) = w) ↔ ∀ i ∈ J, w i = a i := by
  obtain ⟨η,hη,h⟩ := polynomial ε b he hb
  refine ⟨η,hη,?_⟩
  filter_upwards [h] with n hn
  intro m hm R hR _ X Y hX hY
  simpa only [Conclusion,cost,Cube,output,Fintype.card_fin] using hn m hm R hR X Y hX hY

end Sparse.Index
