import FragPosterior

/-! Integrated pair bound for the discarded intersections in one round. -/

noncomputable section
namespace Frag
open Finset
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {D : I → Finset V} {μ : I → ℝ} {p R : ℝ} {j : ℕ}

def tiny (n : ℕ) := ((2:ℝ)^n)⁻¹
lemma tiny_pos (n : ℕ) : 0 < tiny n := by unfold tiny; positivity
lemma tiny_mono {m n : ℕ} (hmn : m ≤ n) : tiny n ≤ tiny m :=
  inv_anti₀ (by positivity : 0 < (2:ℝ)^m) (pow_le_pow_right₀ (by norm_num) hmn)
lemma tiny_add (m n : ℕ) : tiny (m+n) = tiny m * tiny n := by
  simp [tiny, pow_add, mul_inv, mul_comm]

/-- Spread on annotated fragments, without combining repeated subsets. -/
structure Cap (R : ℝ) (μ : I → ℝ) (D : I → Finset V) : Prop where
  nn : ∀ i, 0 ≤ μ i
  cap : ∀ T : Finset V, (∑ i, if T ⊆ D i then μ i else 0) ≤ (R ^ T.card)⁻¹

omit [Fintype V] in
lemma Cap.mass (h : Cap R μ D) : ∑ i, μ i ≤ 1 := by simpa using h.cap ∅

omit [Fintype V] in
lemma Cap.shrink (h : Cap R μ D) {D' : I → Finset V}
    (hs : ∀ i, 0 < μ i → D' i ⊆ D i) : Cap R μ D' := by
  refine ⟨h.nn, fun T => le_trans (sum_le_sum fun i _ => ?_) (h.cap T)⟩
  rcases (h.nn i).eq_or_lt with he|hi
  · simp [← he]
  by_cases hh : T ⊆ D' i
  · rw [if_pos hh, if_pos (hh.trans (hs i hi))]
  · rw [if_neg hh]; split <;> simp [h.nn]

omit [Fintype V] in
lemma Cap.one_subset (h : Cap R μ D) (hp : 0 < p) (_hR : 0 < R)
    (hpr : (2:ℝ)^24 ≤ p * R) (T : Finset V) :
    (∑ k, if T ⊆ D k ∧ j < 2 * T.card then μ k * (p ^ T.card)⁻¹ else 0)
      ≤ tiny (12*j) := by
  by_cases ht : j < 2 * T.card
  · simp only [ht, and_true]
    calc
      _ = (∑ k, if T ⊆ D k then μ k else 0) * (p ^ T.card)⁻¹ := by
        simp [sum_mul, ite_mul]
      _ ≤ (R ^ T.card)⁻¹ * (p ^ T.card)⁻¹ :=
        mul_le_mul_of_nonneg_right (h.cap T) (by positivity)
      _ = ((p * R) ^ T.card)⁻¹ := by rw [mul_pow, mul_inv_rev]
      _ ≤ _ := by
        apply inv_anti₀ (by positivity : 0 < (2:ℝ)^(12*j))
        exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (show 12*j ≤ 24*T.card by omega)) (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hpr _)
  · simpa [ht] using (tiny_pos (12*j)).le

omit [Fintype V] in
lemma Cap.fixed (h : Cap R μ D) (hp : 0 < p) (hR : 0 < R)
    (hpr : (2:ℝ)^24 ≤ p * R) {x : Finset V} (hx : x.card ≤ j) :
    (∑ k, if (x ∩ D k).card ≤ j / 2 then 0 else μ k * (p ^ (x ∩ D k).card)⁻¹)
        ≤ tiny (11*j) := by
  let c (T : Finset V) (k : I) := if T ⊆ D k ∧ j < 2 * T.card
    then μ k * (p ^ T.card)⁻¹ else 0
  have hc (T : Finset V) (k : I) : 0 ≤ c T k := by
    unfold c
    split
    · exact mul_nonneg (h.nn _) (by positivity)
    · exact le_rfl
  calc
    _ ≤ ∑ k, ∑ T ∈ x.powerset, c T k := by
      refine sum_le_sum fun k _ => ?_
      split
      · exact sum_nonneg fun T _ => hc T k
      · rename_i hbig
        refine le_trans ?_ (single_le_sum (f := fun T => c T k)
          (fun T _ => hc T k) (mem_powerset.mpr (inter_subset_left : x ∩ D k ⊆ x)))
        exact le_of_eq (if_pos ⟨inter_subset_right, by omega⟩).symm
    _ ≤ ∑ _T ∈ x.powerset, tiny (12*j) := by
      rw [sum_comm]
      exact sum_le_sum fun T _ => h.one_subset hp hR hpr T
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        hx) (tiny_pos _).le).trans ?_
      rw [show 12*j = j + 11*j by omega, tiny_add, tiny, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]

def wt (μ : I → ℝ) (D : I → Finset V) (p : ℝ) (U : Finset V) (i : I) :=
  μ i * like p (D i) U

omit [Fintype V] in
lemma wt_nn (h : Cap R μ D) (hp : 0 < p) (U : Finset V) (i : I) :
    0 ≤ wt μ D p U i := mul_nonneg (h.nn _) (like_nn hp.le _ _)

omit [Fintype I] in
lemma plant_weight (hp : 0 < p) (μ : I → ℝ) (D : I → Finset V) (i : I)
    (f : Finset V → ℝ) :
    (∑ B, ber p B * (μ i * f (B ∪ D i))) =
      ∑ U, ber p U * (wt μ D p U i * f U) := by
  rw [plant hp (D i) (fun U => μ i * f U)]
  refine sum_congr rfl fun U _ => ?_
  unfold wt
  ring

omit [Fintype I] in
lemma wt_integral (hp : 0 < p) (μ : I → ℝ) (D : I → Finset V) (i : I) :
    (∑ U, ber p U * wt μ D p U i) = μ i := by
  simpa only [mul_one, ← sum_mul, ber_sum, one_mul] using
    (plant_weight hp μ D i (fun _ => 1)).symm

lemma like_pair (hp : 0 < p) (x y : Finset V) :
    (∑ U, ber p U * (like p x U * like p y U)) = (p ^ (x ∩ y).card)⁻¹ := by
  calc
    _ = (∑ U, ber p U * like p (x ∪ y) U) * (p ^ (x ∩ y).card)⁻¹ := by
      rw [sum_mul]
      refine sum_congr rfl fun U _ => ?_
      rw [mul_assoc]
      unfold like
      simp only [union_subset_iff]
      by_cases hx : x ⊆ U <;> by_cases hy : y ⊆ U <;> simp only [hx, hy, and_self,
        and_false, false_and, if_true, if_false, mul_zero, zero_mul]
      rw [← mul_inv, ← pow_add, ← mul_inv (p ^ (x ∪ y).card), ← pow_add, card_union_add_card_inter]
    _ = _ := by rw [like_sum hp, one_mul]

/-- The expected unnormalised posterior weight of bad pairs. -/
theorem energy (h : Cap R μ D) (hp : 0 < p) (hR : 0 < R)
    (hpr : (2:ℝ)^24 ≤ p * R) (hj : ∀ i, 0 < μ i → (D i).card ≤ j) :
    (∑ U, ber p U * bad (wt μ D p U) (fun i k => (D i ∩ D k).card ≤ j / 2))
      ≤ tiny (11*j) := by
  unfold bad
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, μ i * tiny (11*j) := by
      refine sum_le_sum fun i _ => ?_
      rcases (h.nn i).eq_or_lt with hi|hi
      · simp [wt, ← hi]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.fixed hp hR hpr (hj i hi)) hi.le)
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun k _ => ?_
      by_cases hk : (D i ∩ D k).card ≤ j / 2
      · simp [hk]
      simp only [if_neg hk]
      rw [← like_pair hp (D i) (D k), mul_sum, mul_sum]
      refine sum_le_sum fun U _ => ?_
      unfold wt
      exact le_of_eq (by ring)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left (tiny_pos _).le h.mass

end Frag
