import ProjectionTest
namespace Astra.Moment
noncomputable section
open Classical Finset Real Module
open scoped RealInnerProductSpace
variable {E J L B : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype L] [Nonempty L] [Fintype B] {R d : ℕ}

lemma proj_bound (W : Submodule ℝ E) (x : B → E) (a : ℝ)
    (control : ∀ v, ‖v‖ = 1 → ∑ i, ⟪v,x i⟫^2 ≤ a) :
    ∑ i, ⟪proj W (x i), x i⟫ ≤ finrank ℝ W * a := by
  simp_rw [proj_sum]
  rw [sum_comm]
  let b := stdOrthonormalBasis ℝ W
  have he (j) (_ : j ∈ univ) := control (b j : E) (b.norm_eq_one j)
  simpa [b] using sum_le_sum he

def Miss (x : B → E) (W : L → Submodule ℝ E) :=
    univ.filter (fun i => ∑ l, ⟪proj (W l) (x i),x i⟫ ≤ (Fintype.card L:ℝ)/4)

lemma too_many (x : B → E) (W : L → Submodule ℝ E) (a : ℝ)
    (control : ∀ v, ‖v‖ = 1 → ∑ i, ⟪v,x i⟫^2 ≤ a) :
    ((Fintype.card B:ℝ) - (Miss x W).card)*(Fintype.card L/4:ℝ) ≤
      (∑ l, (finrank ℝ (W l):ℝ))*a := by
  let f (i) := ∑ l, ⟪proj (W l) (x i),x i⟫
  let S := univ \ Miss x W
  have hp (i) : 0 ≤ f i := by
    unfold f; simp_rw [proj_sum]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have low (i) (hi : i ∈ S) : (Fintype.card L:ℝ)/4 ≤ f i := by
    by_contra! h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h.le⟩)
  have he := (sum_le_sum low).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => hp i))
  have hh : (S.card:ℝ) = (Fintype.card B:ℝ) - (Miss x W).card := by
    rw [show S.card = Fintype.card B - (Miss x W).card by unfold S; rw [card_sdiff (subset_univ _),card_univ],
      Nat.cast_sub (card_le_univ _)]
  rw [sum_const,nsmul_eq_mul,hh] at he
  refine he.trans ?_
  unfold f
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun l _ => proj_bound _ _ _ control

lemma wide_average {t : ℕ} (ht : 0 < t)
    (x : Fin t × Fin R → E) (W : L → Submodule ℝ E)
    (control : ∀ v, ‖v‖ = 1 → ∑ i, ⟪v,x i⟫^2 ≤ 4*t)
    (few : 2*(Miss x W).card ≤ t*R) :
    Fintype.card L * R ≤ 32*∑ l, finrank ℝ (W l) := by
  have hi := too_many x W _ control
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at hi
  have sm : 2*((Miss x W).card:ℝ) ≤ (t:ℝ)*R := by exact_mod_cast few
  have pos := mul_le_mul_of_nonneg_right sm (Nat.cast_nonneg (Fintype.card L))
  have eq : (Fintype.card L:ℝ)*R ≤ 32*∑ l, (finrank ℝ (W l):ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by positivity)
    linarith only [pos,hi]
  exact_mod_cast eq

end
end Astra.Moment
