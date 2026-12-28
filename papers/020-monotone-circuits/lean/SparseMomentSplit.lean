import SparseMomentScore
/-! Remove the largest coordinate of each Fourier set. A positive offset
on both signs keeps the two normalized laws bounded without a small-mass
case. It cancels identically in their difference. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]
  {p N : ℝ} (P : Law (Finset V))

theorem Law.bias_exists {α : Type*} [Fintype α] (Q : Law α)
    (F : α → ℝ) (hF : ∀ i, 0 ≤ F i) (h : 0 < Q.E F) :
    ∃ R : Law α, ∀ i, Q.E F * R.mass i = Q.mass i * F i := by
  classical
  let m := fun i => Q.mass i * F i / Q.E F
  have hn (i) : 0 ≤ m i := div_nonneg (mul_nonneg (Q.mass_nn _) (hF _)) h.le
  have hs : ∑ i, m i = 1 := by
    unfold m
    simp only [div_eq_mul_inv,← sum_mul,← Q.expand,mul_inv_cancel₀ h.ne']
  refine ⟨Law.ofMass m hn hs,fun i => ?_⟩
  have he : (Law.ofMass m hn hs).mass i = m i := by
    simp [Law.mass,Law.prob,Law.ofMass,mul_ite]
  rw [he]
  exact mul_div_cancel₀ _ h.ne'

theorem split_part (hp : 0 < p) (h1 : p < 1) (hN : 1 ≤ N) (i : V)
    (g : ℝ → ℝ) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ |r|) :
    ∃ (Q : Law (Finset V)) (c : ℝ),
      0 ≤ c ∧ c ≤ N⁻¹ + advantage P p i ∧
      (∀ x, Q.mass x ≤ P.mass x * (2*N)) ∧
      ∀ D, c * moment p Q.mass D =
        P.E (fun x => (N⁻¹+g (predBit P p i x)) * char p D x) := by
  let F (x : Finset V) := N⁻¹ + g (predBit P p i x)
  have hn : 0 < N := by linarith
  have hf (x) : N⁻¹ ≤ F x := le_add_of_nonneg_right (hg _).1
  have hfn (x) : 0 ≤ F x := (inv_nonneg.mpr hn.le).trans (hf _)
  have hf' (x) : F x ≤ 2 := by
    have hh := (hg (predBit P p i x)).2.trans (pred_bound P hp h1 i (pre i x)).1
    unfold F
    linarith [inv_le_one_of_one_le₀ hN]
  have hc : N⁻¹ ≤ P.E F := (P.const _).symm.le.trans (P.mono hf)
  have hc' := (inv_pos.mpr hn).trans_le hc
  obtain ⟨Q,hQ⟩ := P.bias_exists F hfn hc'
  refine ⟨Q,P.E F,hc'.le,?_,?_,?_⟩
  · have hh := P.mono (fun x => add_le_add (le_refl N⁻¹) (hg (predBit P p i x)).2)
    conv_rhs at hh => rw [P.add,P.const]
    exact hh
  · intro x
    have h := (mul_le_mul_of_nonneg_right hc (Q.mass_nn x)).trans
      ((hQ x).le.trans (mul_le_mul_of_nonneg_left (hf' x) (P.mass_nn x)))
    rw [inv_mul_le_iff₀ hn] at h
    linarith
  · intro D
    unfold moment
    rw [mul_sum]
    conv_rhs => rw [P.expand]
    exact sum_congr rfl fun x _ => by rw [← mul_assoc,hQ,mul_assoc]

theorem moment_split (hp : 0 < p) (h1 : p < 1) (hN : 1 ≤ N) (i : V) :
    ∃ (Q R : Law (Finset V)),
      (∀ x, Q.mass x ≤ P.mass x * (2*N)) ∧
      (∀ x, R.mass x ≤ P.mass x * (2*N)) ∧
      ∀ D : Finset V, (∀ j ∈ D, j < i) →
        moment p P.mass (insert i D) ^ 2 ≤
        4 * ((N⁻¹)^2 + advantage P p i ^ 2) *
          (moment p Q.mass D ^ 2 + moment p R.mass D ^ 2) := by
  obtain ⟨Q,a,ha,ha',hQ,hA⟩ := split_part P hp h1 hN i (fun r => max r 0)
    (fun r => ⟨le_max_right _ _,max_le (le_abs_self _) (abs_nonneg _)⟩)
  obtain ⟨R,b,hb,hb',hR,hB⟩ := split_part P hp h1 hN i (fun r => max (-r) 0)
    (fun r => ⟨le_max_right _ _,max_le (neg_le_abs _) (abs_nonneg _)⟩)
  refine ⟨Q,R,hQ,hR,fun D hD => ?_⟩
  have hi : i ∉ D := fun h => (lt_irrefl _) (hD i h)
  have hpre (x) : char p D (pre i x) = char p D x :=
    prod_congr rfl fun j hj => by simp [pre,bit,hD j hj]
  have he : moment p P.mass (insert i D) =
      a * moment p Q.mass D - b * moment p R.mass D := by
    rw [hA,hB,← P.sub]
    have hh := predict P hp h1 i (char p D)
    simp_rw [hpre] at hh
    unfold moment
    rw [← P.expand]
    refine Eq.trans ?_ (hh.trans ?_)
    · exact P.congr fun x => by unfold char; rw [prod_insert hi,mul_comm]
    · apply P.congr
      intro x
      rcases le_total (predBit P p i x) 0 with h | h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
        ring
  rw [he]
  have hh (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ N⁻¹ + advantage P p i) (x : ℝ) :
      (t*x)^2 ≤ 2*((N⁻¹)^2 + advantage P p i ^ 2)*x^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply (pow_le_pow_left₀ ht ht' 2).trans
    nlinarith [sq_nonneg (N⁻¹ - advantage P p i)]
  linarith [hh a ha ha' (moment p Q.mass D),hh b hb hb' (moment p R.mass D),
    sq_nonneg (a * moment p Q.mass D + b * moment p R.mass D)]

end Sparse
