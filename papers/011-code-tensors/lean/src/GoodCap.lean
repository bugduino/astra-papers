import ThinGood
noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical ComplexConjugate
variable {V A Q : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  [Fintype Q] [DecidableEq Q] {n d : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem point_overlap (a : V → A) (c : V → ℂ) (U : Finset V) (x : A → ℂ) :
    ‖cross (fun y => ∑ i ∈ U, if y=a i then c i else 0) x‖ ≤ ∑ i ∈ U, ‖c i‖ * ‖x (a i)‖ := by
  apply (cross_le _ _).trans
  unfold overlap
  have E := sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_right
    (norm_sum_le U (fun i => if y=a i then c i else 0)) (norm_nonneg (x y)))
  apply E.trans
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_eq_single_of_mem (a i) (mem_univ _)]
  · rw [if_pos rfl]
  · intro j _ hj
    rw [if_neg hj,norm_zero,zero_mul]

variable (p : Law)
variable {L : Type} [Fintype L] [DecidableEq L] {t : ℕ}

theorem good_cap (sz : Fintype.card L = 2*t)
    (a : V → L → Q) (b : V → labels Q n) (z : V → ℂ) (R : V → Finset V)
    (S : Finset V) (d : ℕ)
    (inc : ∀ i j, j ∈ S → share t a i j → j ∈ R i)
    {B : ℝ} (hb : 0 ≤ B)
    (small : ∀ ω i, i ∈ S → live ω (b i) → ‖kernel p ω (b i) * z i‖^2 ≤ B)
    (ω : sample Q n) (x : ArrayOn L Q) {v : ℝ} (cap : PartialCap t x v) :
    ‖cross (fun y => goodPart p a b z R S d (ω,y)) x‖^2 ≤
      ((d:ℝ)+1)^2 * B * sampleProb p ω * v := by
  let c i := (Real.sqrt (sampleProb p ω) : ℂ) * (kernel p ω (b i) * z i)
  let w i := ‖c i‖ * ‖x (a i)‖
  have wn (i) : 0 ≤ w i := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨U,hu,hU,E⟩ := thin_good (d := d) b R S _ (share_symm t a) inc ω w wn
  have C := cap.indexed sz a U hU
  have pn := sampleProb_nn p ω
  have F : ∑ i ∈ U, w i ≤ Real.sqrt (B * sampleProb p ω) * ∑ i ∈ U, ‖x (a i)‖ := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.le_sqrt_of_sq_le
    obtain ⟨mem,on,_⟩ := mem_filter.mp (hu hi)
    unfold c
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt pn,mul_comm]
    exact mul_le_mul_of_nonneg_right (small ω i mem on) pn
  have H := (point_overlap a c (useful b R S d ω) x).trans
    (E.trans (mul_le_mul_of_nonneg_left F (by positivity)))
  apply (pow_le_pow_left₀ (norm_nonneg _) H 2).trans
  rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hb pn),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left C (by positivity)

end Candidate.Mask
