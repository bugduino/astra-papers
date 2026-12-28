import FragMixedColor

/-! The quantitative payment for the color code. -/
noncomputable section
namespace Frag.Mixed
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {K j : ℕ} {r s p u : ℝ} {D z : Parts V}

def pen (K : ℕ) (e : Finset V) : ℝ := if e.card = 2 then 1/(4*K) else 1
def charge (K j : ℕ) (D : Parts V) := (4/25:ℝ)^j * ∏ e ∈ D, pen K e

omit [Fintype V] [DecidableEq V] in
lemma charge_pos (hk : 0 < K) (j : ℕ) (D : Parts V) : 0 < charge K j D := by
  refine mul_pos (by positivity) (prod_pos fun e _ => ?_)
  unfold pen
  split <;> positivity

omit [Fintype V] [DecidableEq V] in
lemma code_count (hd : D.card ≤ K) : (K:ℝ)^(pairs D).card ≤ (Fintype.card (Codes K D) : ℝ) := by
  have hc : (pairs D).card ≤ K := (card_le_card (filter_subset _ _)).trans hd
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
  exact_mod_cast (Nat.pow_le_pow_left (show K ≤ 2*K + 1 - (pairs D).card by omega)
    _).trans (Nat.pow_sub_le_descFactorial (2*K) _)

omit [Fintype V] in
lemma code_charge (hz : Valid z) (hd : D ⊆ z) (hj : z.card ≤ j) (hk : 0 < K)
    (σ : Codes K D) : charge K j D ≤
      (K:ℝ)^(pairs D).card * ∏ e ∈ z, prob K (code D σ e)^e.card := by
  have hf (D : Parts V) (hd : D ⊆ z) : z.filter (· ∈ D) = D := by
    ext e
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hd h,h⟩⟩
  have hp : pairs D ⊆ z := (filter_subset _ _).trans hd
  have hn : 0 ≤ ∏ e ∈ D, pen K e := prod_nonneg fun e _ => by unfold pen; split <;> positivity
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ) ≤ 4/25) (by norm_num) hj) hn) ?_
  rw [← prod_const, ← prod_const (s := pairs D) (K:ℝ)]
  have he : (∏ e ∈ D, pen K e) = ∏ e ∈ z, if e ∈ D then pen K e else 1 := by
    rw [← prod_filter,hf _ hd]
  have he' : (∏ _e ∈ pairs D, (K:ℝ)) = ∏ e ∈ z, if e ∈ pairs D then (K:ℝ) else 1 := by
    rw [← prod_filter,hf _ hp]
  rw [he,he',← prod_mul_distrib,← prod_mul_distrib]
  refine prod_le_prod (fun e he => ?_) (fun e he => ?_)
  · unfold pen
    split_ifs <;> positivity
  · have hh := hz.size e he
    by_cases h : e ∈ D <;> rcases hh with hh|hh <;>
      simp [code,pairs,h,hh,pen,prob]
    all_goals norm_num
    all_goals field_simp
    all_goals apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    all_goals nlinarith

lemma color_lower (hz : Valid z) (hd : D ⊆ z) (hj : z.card ≤ j) (hjk : j ≤ K)
    (hk : 0 < K) : charge K j D ≤ mass (law K) (Encoded K z D) := by
  rw [encoded_mass hz hd hk]
  have hn (σ : Codes K D) : 0 ≤ ∏ e ∈ z, prob K (code D σ e)^e.card :=
    prod_nonneg fun _ _ => pow_nonneg (prob_nn _ _) _
  have hh := code_count (((card_le_card hd).trans hj).trans hjk)
  have hc : (0:ℝ) < Fintype.card (Codes K D) := lt_of_lt_of_le (by positivity) hh
  apply le_of_mul_le_mul_left _ hc
  rw [← card_univ, ← nsmul_eq_mul,← sum_const]
  conv_rhs => rw [mul_sum]
  exact sum_le_sum fun σ _ => (code_charge hz hd hj hk σ).trans
    (mul_le_mul_of_nonneg_right hh (hn _))

def price (r s : ℝ) (e : Finset V) := if e.card = 2 then r⁻¹ else s⁻¹

/-- u bounds both dimensionless parameters in the proof. -/
structure Rates (K : ℕ) (r s p u : ℝ) : Prop where
  Kpos : 0 < K
  rpos : 0 < r
  spos : 0 < s
  ppos : 0 < p
  pone : p ≤ 1
  upos : 0 < u
  uone : u < 1
  pair : 1000*K ≤ u * p^2 * r
  single : 1000 ≤ u * p * s

omit [Fintype V] [DecidableEq V] in
lemma Rates.part (h : Rates K r s p u) {e : Finset V} (he : e.card = 1 ∨ e.card = 2) :
    price r s e ≤ (u/250) * p^e.card * pen K e := by
  have hK := h.Kpos
  have hr := h.rpos
  have hs := h.spos
  rcases he with he|he
  · simp [price,pen,he]
    rw [inv_le_iff_one_le_mul₀ hs]
    linarith [h.single]
  · simp [price,pen,he]
    rw [inv_le_iff_one_le_mul₀ hr]
    field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [h.pair]

omit [Fintype V] in
lemma Rates.price_bound (h : Rates K r s p u) (hv : Valid D) (hj : j/2 < D.card) :
    (∏ e ∈ D, price r s e) ≤
      u^(j/2+1) / 2^j * p^(verts D).card * charge K j D := by
  have hp := h.ppos
  have hu := h.upos
  have hh : (u/250)^D.card ≤ u^(j/2+1) / 2^j * (4/25:ℝ)^j := by
    have hc : (25/2:ℝ)^j ≤ 250^D.card := by
      refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 25/2)
        (show j ≤ 2*D.card by omega)) ?_
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [div_pow,show u^(j/2+1) / 2^j * (4/25:ℝ)^j = u^(j/2+1) / (25/2:ℝ)^j by
      rw [div_mul_eq_mul_div,← div_div_eq_mul_div,← div_pow]; norm_num]
    exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one hu.le h.uone.le hj) (by positivity) hc
  have hr := h.rpos
  have hs := h.spos
  refine le_trans (prod_le_prod (fun e _ => by unfold price; split <;> positivity)
    (fun e he => h.part (hv.size _ he))) ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,← hv.card]
  have hn : 0 ≤ ∏ e ∈ D, pen K e := prod_nonneg fun _ _ => by unfold pen; split <;> positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (pow_nonneg hp.le _)) hn) ?_
  unfold charge
  exact le_of_eq (by ring)
end Frag.Mixed
