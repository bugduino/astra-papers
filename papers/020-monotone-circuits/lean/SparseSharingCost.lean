import SparsePrice

/-! Comparing the log-test after the shared replacement with the price
on original arrays. The average change of marginal log-likelihood is a
relative entropy and is nonnegative. -/
noncomputable section
namespace Sparse
open Finset
open Real (log exp)
variable {V : Type*} [Fintype V] [DecidableEq V]
  {p t θ b L a d l σ τ : ℝ} {μ : Law (Finset V)} {r u : ℕ}

namespace Tilt
variable (A : Tilt p μ)

theorem marg_pos (h : Rates θ l σ τ) (R : Repetitions V r (p/2) (2*θ))
    {K : Finset V} (hk : 0 < A.weight (1/2) K) (T : Finset V) (ht : T ⊆ K)
    (z : Trial V r) (hz : 0 < (R.trial h.θ₂pos h.θ₂lt K).mass z) (i : Fin r) :
    0 < A.weight θ (changed T z i) := by
  let F (x) : ℝ := if x = changed T z i then 1 else 0
  have he : A.weight θ (changed T z i) = A.avg (1/2) (fun U => thin (2*θ) U F) := by
    rw [A.avg_comp half_pos half_lt h.θ₂pos h.θ₂lt, show (1:ℝ)/2*(2*θ) = θ by ring,
      A.avg_eq h.θpos h.θlt]
    simp [F,mul_ite]
  rw [he,A.avg_eq half_pos half_lt]
  have hn (U) (_ : U ∈ univ) : 0 ≤ A.weight (1/2) U * thin (2*θ) U F :=
    mul_nonneg (A.weight_nn half_pos half_lt _)
      (sum_nonneg fun w _ => mul_nonneg (ber_pos h.θ₂pos h.θ₂lt w).le
        (by unfold F; split <;> norm_num))
  apply lt_of_lt_of_le _ (single_le_sum hn (mem_univ K))
  apply mul_pos hk
  rw [← R.trial_new h.θ₂pos h.θ₂lt K T ht i F,Law.expand]
  have hn' (y : Trial V r) (_ : y ∈ univ) :
      0 ≤ (R.trial h.θ₂pos h.θ₂lt K).mass y * F (changed T y i) :=
    mul_nonneg (Law.mass_nn _ _) (by unfold F; split <;> norm_num)
  exact lt_of_lt_of_le (by simpa [F] using hz) (single_le_sum hn' (mem_univ z))

def drift (θ : ℝ) (x : Finset V) :=
  log (A.weight θ x) - log (Frag.ber (p*θ) x)

theorem drift_nn (h : Rates θ l σ τ) :
    0 ≤ A.avg (1/2) (fun K => thin (2*θ) K (A.drift θ)) := by
  rw [A.avg_comp half_pos half_lt h.θ₂pos h.θ₂lt, show (1:ℝ)/2*(2*θ) = θ by ring,
      A.avg_eq h.θpos h.θlt]
  have hp := rate_prod A.hp A.hp1 h.θpos h.θlt
  apply (kl_nn (A.weight_nn h.θpos h.θlt) (A.weight_sum h.θpos h.θlt)
    (ber_pos hp.1 hp.2) (Frag.ber_sum (p*θ) V)).trans
  apply sum_le_sum
  intro x _
  rcases (A.weight_nn h.θpos h.θlt x).eq_or_lt with he | hp'
  · rw [← he,zero_mul,zero_mul]
  · rw [Real.log_div hp'.ne' (ber_pos hp.1 hp.2 _).ne']
    exact le_rfl

theorem point_price (h : Rates θ l σ τ) (b L a : ℝ) (u : ℕ)
    (x : ArrayOn V r) (T w : Finset V) (hm : ∀ i, 0 < A.weight θ (share T x w i)) :
    log (A.partition θ L a u (share T x w)) - fee b r * T.card +
      (∑ i, log (A.weight θ (share T x w i))) -
      (∑ i, log (Frag.ber (p*θ) (x i))) ≤ A.receipt θ b L a u x := by
  have hpt := rate_prod A.hp A.hp1 h.θpos h.θlt
  have hp (i : Fin r) := ber_pos hpt.1 hpt.2 (x i)
  have he : exp (-fee b r * T.card) *
      (iid (A.weight θ) (share T x w) * A.partition θ L a u (share T x w)) ≤
      decoder b (A.weight θ) (A.partition θ L a u) x :=
    decoder_bound b (A.weight_nn h.θpos h.θlt) (A.partition_pos _ _ _ _)
      x T (fun _ => T ∩ w) (fun _ => inter_subset_left)
  have hi : 0 < iid (A.weight θ) (share T x w) := prod_pos fun i _ => hm i
  have hz := A.partition_pos θ L a u (share T x w)
  have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos hi hz)) he
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hi hz).ne',Real.log_exp,
    Real.log_mul hi.ne' hz.ne'] at hh
  unfold receipt
  unfold iid at hh ⊢
  rw [Real.log_prod _ _ (fun i _ => (hm i).ne')] at hh
  rw [Real.log_prod _ _ (fun i _ => (hp i).ne')]
  linarith

theorem shared_price (h : Rates θ l σ τ) (R : Repetitions V r (p/2) (2*θ))
    {K : Finset V} (hk : 0 < A.weight (1/2) K) (T : Finset V) (ht : T ⊆ K)
    (b L a : ℝ) (u : ℕ) :
    (R.trial h.θ₂pos h.θ₂lt K).E (fun z => log (A.partition θ L a u (changed T z))) -
      fee b r * T.card + r * thin (2*θ) K (A.drift θ) ≤
    (R.kernel K).E (A.receipt θ b L a u) := by
  let P := R.trial h.θ₂pos h.θ₂lt K
  let Z := fun z : Trial V r => log (A.partition θ L a u (changed T z))
  let G := fun v => log (A.weight θ v)
  let H := fun v : Finset V => log (Frag.ber (p*θ) v)
  have hh : P.E (fun z => Z z - fee b r*T.card +
      (∑ i, G (changed T z i)) - ∑ i, H (z.2 i)) ≤
      P.E (fun z => A.receipt θ b L a u z.2) :=
    P.mono_mass fun z hz => A.point_price h b L a u z.2 T z.1 (A.marg_pos h R hk T ht z hz)
  have he (i) : P.E (fun z => G (changed T z i)) = thin (2*θ) K G :=
    R.trial_new _ _ K T ht i G
  have he' (i) : P.E (fun z => H (z.2 i)) = thin (2*θ) K H :=
    (R.trial_old _ _ K (fun x => H (x i))).trans (R.single K i H)
  have hb : P.E (fun z => A.receipt θ b L a u z.2) = (R.kernel K).E (A.receipt θ b L a u) :=
    R.trial_old _ _ _ _
  rw [hb,P.sub,P.add,P.sub,P.const,P.sum,P.sum] at hh
  simp only [he,he',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hd : thin (2*θ) K (A.drift θ) = thin (2*θ) K G - thin (2*θ) K H := by
    simp only [thin,drift,G,H,mul_sub,sum_sub_distrib]
  rw [hd]
  change P.E Z - _ + _ ≤ _
  linarith

end Tilt
end Sparse
