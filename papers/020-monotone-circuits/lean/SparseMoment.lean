import SparseMomentSplit
/-! Quantitative low-level bound for arbitrary laws dominated by a
polynomial multiple of a biased product law. -/
noncomputable section
namespace Sparse
open Finset
open Real (log)
variable {V : Type*} [Fintype V] [LinearOrder V]
  {p N C M : ℝ} (P : Law (Finset V))

def level (p : ℝ) (j : ℕ) :=
  ∑ D ∈ powersetCard j (univ : Finset V), moment p P.mass D ^ 2

def part (j : ℕ) (i : V) :=
  (powersetCard j (univ : Finset V)).filter (fun D => ∀ k ∈ D, k < i)

theorem by_max (p : ℝ) (j : ℕ) :
    level P p (j+1) ≤ ∑ i, ∑ D ∈ part j i, moment p P.mass (insert i D) ^ 2 := by
  let S := (univ : Finset V).sigma (part j)
  let f (z : Σ _ : V, Finset V) := insert z.1 z.2
  have hh : powersetCard (j+1) (univ : Finset V) ⊆ S.image f := by
    intro D hd
    have hc := (mem_powersetCard.mp hd).2
    have hn : D.Nonempty := card_pos.mp (by omega)
    let i := D.max' hn
    have hi : i ∈ D := max'_mem _ _
    have hpart : D.erase i ∈ part j i := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_erase_of_mem hi,hc]; omega⟩,
       fun k hk => lt_of_le_of_ne (D.le_max' k (mem_erase.mp hk).2) (mem_erase.mp hk).1⟩
    exact mem_image.mpr ⟨⟨i,D.erase i⟩,mem_sigma.mpr ⟨mem_univ _,hpart⟩,insert_erase hi⟩
  rw [sum_sigma']
  refine le_trans (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => sq_nonneg _)) ?_
  exact sum_image_le_of_nonneg (fun _ _ => sq_nonneg _)

def levelC (C : ℝ) := 128 * (1+log C)

theorem levelC_pos (hc : 1 ≤ C) : 0 < levelC C := by
  unfold levelC
  linarith [Real.log_nonneg hc]

theorem level_step (hp : 0 < p) (h1 : p < 1) (hN : 1 ≤ N) (hn : Fintype.card V ≤ N)
    (hc : 1 ≤ C) (j : ℕ)
    (hcap : ∀ x, P.mass x * (2*N)^(j+1) ≤ C * Frag.ber p x)
    (ih : ∀ Q : Law (Finset V), (∀ x, Q.mass x * (2*N)^j ≤ C * Frag.ber p x) →
      level Q p j ≤ levelC C ^ j)
    (hm : 0 < M) (h : ∀ i, P.E (fun x => |bit p i x|) ≤ M) :
    level P p (j+1) ≤ (levelC C ^ (j+1))/2 * (M + N⁻¹) := by
  have hN' : 0 < N := by linarith
  have hcap' (x) : P.mass x ≤ C * Frag.ber p x :=
    (le_mul_of_one_le_right (P.mass_nn _) (one_le_pow₀ (by linarith : 1 ≤ 2*N))).trans (hcap x)
  have he (Q : Law (Finset V)) (hq : ∀ x, Q.mass x ≤ P.mass x * (2*N)) (i) :
      (∑ D ∈ part j i, moment p Q.mass D ^ 2) ≤ levelC C ^ j := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    apply ih
    intro x
    apply (mul_le_mul_of_nonneg_right (hq _) (by positivity : 0 ≤ (2*N)^j)).trans
    rw [mul_assoc,← pow_succ']
    exact hcap x
  have hh (i : V) :
      (∑ D ∈ part j i, moment p P.mass (insert i D) ^ 2) ≤
      8 * ((N⁻¹)^2 + advantage P p i ^ 2) * levelC C ^ j := by
    obtain ⟨Q,R,hQ,hR,hs⟩ := moment_split P hp h1 hN i
    refine le_trans (sum_le_sum (s:=part j i) (fun D hD => hs D (mem_filter.mp hD).2)) ?_
    rw [← mul_sum,sum_add_distrib]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (he Q hQ i) (he R hR i))
      (show 0 ≤ 4*((N⁻¹)^2 + advantage P p i ^ 2) by positivity))
    exact le_of_eq (by ring)
  refine (by_max P p j).trans ((sum_le_sum (s:=univ) (fun i _ => hh i)).trans ?_)
  rw [← sum_mul,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,pow_succ]
  have hsum := adv_sum P hp h1 hm h hc hcap'
  have hn' : (Fintype.card V : ℝ) * (N⁻¹)^2 ≤ N⁻¹ := by
    apply (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans
    exact le_of_eq (by field_simp; ring)
  have haux : 8*((Fintype.card V : ℝ)*(N⁻¹)^2 + ∑ i, advantage P p i ^ 2)
      ≤ (levelC C / 2) * (M + N⁻¹) := by
    unfold levelC
    nlinarith [mul_nonneg (Real.log_nonneg hc) (inv_nonneg.mpr hN'.le),
      inv_nonneg.mpr hN'.le]
  exact (mul_le_mul_of_nonneg_right haux (pow_nonneg (levelC_pos hc).le _)).trans
    (le_of_eq (by ring))

theorem level_basic (hp : 0 < p) (h1 : p < 1) (hN : 1 ≤ N) (hn : Fintype.card V ≤ N)
    (hc : 1 ≤ C) (j : ℕ) (hcap : ∀ x, P.mass x * (2*N)^j ≤ C * Frag.ber p x) :
    level P p j ≤ levelC C ^ j := by
  induction j generalizing P with
  | zero => simp [level,moment,char,P.mass_sum]
  | succ j ih =>
    have hh := level_step P hp h1 hN hn hc j hcap ih zero_lt_one
      (fun i => (P.mono (bit_abs hp h1 i)).trans (P.const _).le)
    apply hh.trans
    have hL := pow_pos (levelC_pos hc) (j+1)
    nlinarith [inv_le_one_of_one_le₀ hN]

theorem level_low (hp : 0 < p) (h1 : p < 1) (hN : 1 ≤ N) (hn : Fintype.card V ≤ N)
    (hc : 1 ≤ C) (j : ℕ) (hj : 0 < j) (hcap : ∀ x, P.mass x * (2*N)^j ≤ C * Frag.ber p x)
    (hm : 0 < M) (h : ∀ i, P.E (fun x => |bit p i x|) ≤ M) :
    level P p j ≤ (levelC C ^ j) * (M + N⁻¹) := by
  cases j with
  | zero => contradiction
  | succ j =>
    have hh := level_step P hp h1 hN hn hc j hcap
      (fun Q => level_basic Q hp h1 hN hn hc j) hm h
    have hN' : 0 < N := by linarith
    have hL := pow_pos (levelC_pos hc) (j+1)
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Sparse
