import FragVariation

/-! Completing a joint law after moving one marginal. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] {μ b : X → ℝ} {ν : Y → ℝ}
  {K : X → Y → ℝ} {δ : ℝ}

lemma repair (hn : ∀ i j, 0 ≤ K i j) (hm : ∀ i, ∑ j, K i j = μ i)
    (hy : ∀ j, ∑ i, K i j = ν j) (hν : ∑ j, ν j = 1)
    (hb : ∀ i, 0 < b i) (hmb : ∑ i, b i = 1) (hd : 0 < δ)
    (hk : Sparse.kl μ b ≤ δ^2) (R : X → Y → Prop)
    (hs : ∀ i j, 0 < K i j → R i j) :
    ∃ L : X → Y → ℝ, (∀ i j, 0 ≤ L i j) ∧ (∀ i, ∑ j, L i j = b i) ∧
      (∀ j, ∑ i, L i j = ν j) ∧ 1-2*δ ≤ ∑ i, mass (L i) (R i) := by
  have hm' : ∑ i, μ i = 1 := by simp_rw [← hm]; rw [sum_comm]; simp_rw [hy,hν]
  have hμ (i : X) : 0 ≤ μ i := by rw [← hm]; exact sum_nonneg fun j _ => hn i j
  let d (i : X) := min (μ i) (b i) / μ i
  have hd0 (i : X) : 0 ≤ d i := div_nonneg (le_min (hμ i) (hb i).le) (hμ i)
  have hd1 (i : X) : d i ≤ 1 := by
    rcases (hμ i).eq_or_lt with h|h
    · simp [d,← h]
    · exact (div_le_one h).mpr (min_le_left _ _)
  let A (i : X) (j : Y) := d i * K i j
  have ha (i : X) : ∑ j, A i j = min (μ i) (b i) := by
    unfold A
    rw [← mul_sum,hm]
    rcases (hμ i).eq_or_lt with h|h
    · simp [d,← h,(hb i).le]
    exact div_mul_cancel₀ _ h.ne'
  let a (i : X) := b i - ∑ j, A i j
  let c (j : Y) := ν j - ∑ i, A i j
  have han (i : X) : 0 ≤ a i := by unfold a; rw [ha]; exact sub_nonneg.mpr (min_le_right _ _)
  have hcn (j : Y) : 0 ≤ c j := by
    unfold c
    rw [← hy]
    exact sub_nonneg.mpr (sum_le_sum fun i _ => mul_le_of_le_one_left (hn i j) (hd1 _))
  let t := ∑ i, a i
  have ht : ∑ j, c j = t := by
    unfold t a c
    rw [sum_sub_distrib,sum_sub_distrib,hmb,hν,sum_comm]
  have ht0 : 0 ≤ t := sum_nonneg fun i _ => han i
  let L (i : X) (j : Y) := A i j + a i * c j / t
  have hlo (i : X) (j : Y) : A i j ≤ L i j :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (han _) (hcn _)) ht0)
  have hnn (i : X) (j : Y) : 0 ≤ L i j :=
    (mul_nonneg (hd0 _) (hn i j)).trans (hlo i j)
  refine ⟨L,hnn,?_,?_,?_⟩
  · intro i
    unfold L
    rw [sum_add_distrib,← sum_div,← mul_sum _ _ (a i),ht]
    have he : a i * t / t = a i := by
      rcases ht0.eq_or_lt with h|h
      · have hz := le_antisymm ((single_le_sum (f := a) (fun i _ => han i) (mem_univ i)).trans h.ge)
          (han i)
        simp [hz]
      · exact mul_div_cancel_right₀ _ h.ne'
    rw [he]; unfold a; ring
  · intro j
    unfold L
    rw [sum_add_distrib,← sum_div,← sum_mul]
    change _ + t * c j / t = _
    have he : t * c j / t = c j := by
      rcases ht0.eq_or_lt with h|h
      · have hz := le_antisymm ((single_le_sum (f := c) (fun j _ => hcn j) (mem_univ j)).trans
          (ht.le.trans h.ge)) (hcn j)
        simp [hz]
      · rw [mul_comm,mul_div_cancel_right₀ _ h.ne']
    rw [he]; unfold c; ring
  · refine (variation hμ hb hm' hmb hd hk).trans (sum_le_sum fun i _ => ?_)
    rw [← ha]
    refine sum_le_sum fun j _ => ?_
    split
    · exact hlo i j
    · rename_i h
      have hh := le_antisymm (le_of_not_gt (fun h' => h (hs _ _ h'))) (hn i j)
      simp [A,hh]

end Frag
