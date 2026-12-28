import SparseThinning
/-! Product samples beneath a prescribed symbol in finite-alphabet
words. This is the form needed for the matching application. -/
noncomputable section
namespace Sparse
open Filter Finset Topology
variable {b : ℕ} {α : ℝ}

theorem alphabet_slack (hb : 2 ≤ b) (u : ℕ) :
    ∃ z : ℝ, 0 < z ∧ z < b ∧ ((b:ℝ)-1)*geo z⁻¹ u < 1 := by
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hb0 : (0:ℝ) < b := by linarith
  have hx : 0 < (b:ℝ)⁻¹ := inv_pos.mpr hb0
  have hh : ((b:ℝ)-1)*geo (b:ℝ)⁻¹ u < 1 := by
    have ha := congrArg (fun x => (b:ℝ)*x) (geo_id (b:ℝ)⁻¹ u)
    change (b:ℝ)*((1-(b:ℝ)⁻¹)*_) = (b:ℝ)*((b:ℝ)⁻¹*_) at ha
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hb0.ne',mul_sub,mul_inv_cancel₀ hb0.ne',
      mul_one,one_mul] at ha
    rw [ha]
    exact sub_lt_self _ (pow_pos hx _)
  let F (z : ℝ) := ((b:ℝ)-1)*geo z u
  have hc : Continuous F := continuous_const.mul (continuous_finset_sum _ (fun j _ => continuous_id.pow _))
  have h : ∀ᶠ z : ℝ in 𝓝[>] ((b:ℝ)⁻¹), F z < 1 :=
    (hc.continuousWithinAt : ContinuousWithinAt F (Set.Ioi ((b:ℝ)⁻¹)) ((b:ℝ)⁻¹)).eventually
      (gt_mem_nhds hh)
  obtain ⟨z,hz,hz'⟩ := (h.and self_mem_nhdsWithin).exists
  have hlt : (b:ℝ)⁻¹ < z := hz'
  have hp := hx.trans hlt
  exact ⟨z⁻¹,inv_pos.mpr hp,(inv_lt_comm₀ hp hb0).mpr hlt,by rw [inv_inv]; exact hz⟩

theorem supply (b : ℕ) (hb : 2 ≤ b) (α : ℝ) (ha : 0 < α) :
    ∃ z : ℝ, 0 < z ∧ z < b ∧
    ∀ᶠ N : ℕ in atTop, ∀ (V B : Type*) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B],
    Fintype.card V = N → Fintype.card B = b →
    ∀ (P : Law (V → B)) (o : B),
    (∀ (T : Finset V) (w : V → B), P.prob (fun y => ∀ i ∈ T, y i = w i) ≤ (z⁻¹)^T.card) →
    ∀ p : ℝ, 0 < p → p ≤ (N:ℝ)^(-α) →
      Nonempty (Coupling (P.map (fun y => univ.filter (fun i => y i = o))) p (1/25)) := by
  obtain ⟨u,hu⟩ := exists_nat_gt (2/α)
  have hu' : 0 < u := by exact_mod_cast (show (0:ℝ) < u from (by positivity : 0 < 2/α).trans hu)
  obtain ⟨z,hz,hb',hgeo⟩ := alphabet_slack hb u
  refine ⟨z,hz,hb',?_⟩
  have hb0 : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hd : 0 ≤ ((b:ℝ)-1)*geo z⁻¹ u :=
    mul_nonneg (sub_nonneg.mpr hb0) (sum_nonneg fun _ _ => by positivity)
  have he : 0 < -(1-α*((u:ℝ)+1)+1) := by linarith [(div_lt_iff₀ ha).mp hu]
  have hev := (tendsto_rpow_neg_atTop he).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/25))
  simp only [neg_neg] at hev
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (upper hu' hd hgeo ha zero_lt_one), ht.eventually hev,
    ht.eventually (eventually_gt_atTop (1:ℝ))] with N h hε hn
  intro V B _ _ _ _ hV hB P o hP p hp hp'
  have hA := alphabet_avoid P (fun _ => o) (inv_pos.mpr hz).le hP u
  rw [hB] at hA
  have hU := h V (show (Fintype.card V:ℝ) ≤ N by exact_mod_cast hV.le) hA
  exact Coupling.weaken (Coupling.down hU.1
    (Real.rpow_lt_one_of_one_lt_of_neg hn (neg_neg_of_pos ha)) hp hp') hε.le

end Sparse
