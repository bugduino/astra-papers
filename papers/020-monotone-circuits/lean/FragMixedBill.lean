import FragMixedMin

/-! Charge a large discard to its entry in a decoder list. -/
noncomputable section
namespace Frag.Mixed
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {μ : X → ℝ}
  {F : X → Parts V} {r s p u : ℝ} {K j : ℕ}

lemma weight_remove (hp : 0 < p) (h1 : p ≤ 1) {T U : Finset V} (ht : T ⊆ U) :
    ber p (U \ T) * p^T.card ≤ ber p U := by
  have hc := card_le_card ht
  have hu := card_le_univ U
  unfold ber
  rw [card_sdiff ht,mul_right_comm,← pow_add,Nat.sub_add_cancel hc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr h1)
    (sub_le_self _ hp.le) (by omega)) (pow_nonneg hp.le _)

def bill (μ : X → ℝ) (F : X → Parts V) (K j : ℕ) (p : ℝ)
    (Z : Finset V) (x : X) (U : Finset V) (D : Parts V) :=
  if Valid D ∧ j/2 < D.card ∧ verts D ⊆ U then
    if U \ verts D = Z then
      (ber p (U \ verts D) / charge K j D) * (if D ⊆ F x then μ x else 0)
    else 0
  else 0

lemma bill_nn (h : Family r s j μ F) (hr : Rates K r s p u)
    (Z : Finset V) (x : X) (U : Finset V) (D : Parts V) :
    0 ≤ bill μ F K j p Z x U D := by
  unfold bill
  split
  · split
    · exact mul_nonneg (div_nonneg (ber_nn hr.ppos.le hr.pone _) (charge_pos hr.Kpos _ _).le)
        (by split <;> simp [h.nn])
    · exact le_rfl
  · exact le_rfl

lemma bill_bound (h : Family r s j μ F) (hr : Rates K r s p u) (U : Finset V) (D : Parts V) :
    (∑ Z, ∑ x, bill μ F K j p Z x U D) ≤ ber p U * (u^(j/2+1) / 2^j) := by
  have hu := ber_nn hr.ppos.le hr.pone U
  have hnn := hr.upos
  by_cases hv : Valid D ∧ j/2 < D.card ∧ verts D ⊆ U
  · have he : (∑ Z, ∑ x, bill μ F K j p Z x U D) =
        ber p (U \ verts D)/charge K j D * mass μ (fun x => D ⊆ F x) := by
      rw [sum_comm]
      unfold mass
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : D ⊆ F x <;> simp [bill,hv.1,hv.2.1,hv.2.2,hx]
    rw [he]
    have hc := charge_pos hr.Kpos j D
    have hh := ber_nn hr.ppos.le hr.pone (U \ verts D)
    refine le_trans (mul_le_mul_of_nonneg_left ((h.cap _ hv.1).trans
      (hr.price_bound hv.1 hv.2.1)) (div_nonneg hh hc.le)) ?_
    have hw := weight_remove hr.ppos hr.pone hv.2.2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ u^(j/2+1)/2^j))
    exact le_of_eq (by field_simp; ring)
  · simp only [bill,if_neg hv,sum_const_zero]
    positivity

def listCharge (μ : X → ℝ) (F : X → Parts V) (K j : ℕ) (p : ℝ) (χ : V → Color K)
    (Z : Finset V) (x : X) :=
  ∑ U, ∑ D ∈ (decode μ F χ U).powerset, bill μ F K j p Z x U D

lemma list_bound (h : Family r s j μ F) (hr : Rates K r s p u) (χ : V → Color K) :
    (∑ Z, ∑ x, listCharge μ F K j p χ Z x) ≤ u^(j/2+1) := by
  have hsum (Z : Finset V) : (∑ x, listCharge μ F K j p χ Z x) =
      ∑ U, ∑ D ∈ (decode μ F χ U).powerset, ∑ x, bill μ F K j p Z x U D := by
    unfold listCharge
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [hsum]
  rw [sum_comm]
  calc
    _ ≤ ∑ U : Finset V, ber p U * u^(j/2+1) := by
      refine sum_le_sum fun U _ => ?_
      rw [sum_comm]
      refine le_trans (sum_le_sum fun D _ => bill_bound h hr U D) ?_
      rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      have hp := hr.upos
      have hb := ber_nn hr.ppos.le hr.pone U
      refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by norm_num : (1:ℝ) ≤ 2) (decoder_size h χ U)) (by positivity)) ?_
      exact le_of_eq (by field_simp)
    _ = _ := by rw [← sum_mul,ber_sum,one_mul]

lemma charged (h : Family r s j μ F) (hr : Rates K r s p u)
    (Z : Finset V) {x : X} (hx : 0 < μ x)
    (hb : j/2 < (res μ F x Z).card) (χ : V → Color K)
    (he : Encoded K (F (choose μ F x Z)) (res μ F x Z) χ) :
    ber p Z / charge K j (res μ F x Z) * μ x ≤ listCharge μ F K j p χ Z x := by
  let D := res μ F x Z
  let U := Z ∪ verts D
  have hd : D ⊆ F x := (choose_spec hx F Z).2.1
  have hv := (h.val _ hx).sub hd
  refine le_trans ?_ (single_le_sum (f := fun U => ∑ D ∈ (decode μ F χ U).powerset,
    bill μ F K j p Z x U D) (fun U _ => sum_nonneg fun D _ => bill_nn h hr Z x U D) (mem_univ U))
  refine le_trans ?_ (single_le_sum (f := bill μ F K j p Z x U)
    (fun d _ => bill_nn h hr Z x U d) (decoder_list h hx he))
  have hrz : U \ verts D = Z := recover_Z _ _
  rw [bill,if_pos ⟨hv,hb,subset_union_right⟩,if_pos hrz,if_pos hd,hrz]

lemma charged_mean (h : Family r s j μ F) (hr : Rates K r s p u) (hjk : j ≤ K)
    (Z : Finset V) (x : X) :
    ber p Z * (μ x - keep μ F j Z x) ≤
       ∑ χ, law K χ * listCharge μ F K j p χ Z x := by
  have hn (χ : V → Color K) : 0 ≤ listCharge μ F K j p χ Z x :=
    sum_nonneg fun U _ => sum_nonneg fun D _ => bill_nn h hr Z x U D
  have hnn := sum_nonneg (s := univ) (f := fun χ => law K χ * listCharge μ F K j p χ Z x)
    (fun χ _ => mul_nonneg (law_nn _ _) (hn χ))
  rcases (h.nn x).eq_or_lt with h0|hx
  · simpa [keep,← h0] using hnn
  by_cases hb : (res μ F x Z).card ≤ j/2
  · simpa [keep,hb] using hnn
  let D := res μ F x Z
  let z := F (choose μ F x Z)
  have hc := choose_spec hx F Z
  have hcol : charge K j D ≤ mass (law K) (Encoded K z D) :=
    color_lower (h.val _ hc.1) (missed_sub _ _) (h.size _ hc.1) hjk hr.Kpos
  have hpos := charge_pos hr.Kpos j D
  have hw := ber_nn hr.ppos.le hr.pone Z
  rw [keep,if_neg hb,sub_zero]
  calc
    _ = charge K j D * (ber p Z / charge K j D * μ x) := by field_simp
    _ ≤ _ := by
      refine le_trans (mul_le_mul_of_nonneg_right hcol (by positivity)) ?_
      unfold mass
      rw [sum_mul]
      refine sum_le_sum fun χ _ => ?_
      split
      · rename_i he
        exact mul_le_mul_of_nonneg_left (charged h hr Z hx (lt_of_not_ge hb) χ he) (law_nn _ _)
      · rw [zero_mul]; exact mul_nonneg (law_nn _ _) (hn χ)

lemma round_loss (h : Family r s j μ F) (hr : Rates K r s p u) (hjk : j ≤ K) :
    (∑ Z, ber p Z * ((∑ x, μ x) - ∑ x, keep μ F j Z x)) ≤ u^(j/2+1) := by
  simp only [← sum_sub_distrib,mul_sum]
  refine le_trans (sum_le_sum fun Z _ => sum_le_sum fun x _ => charged_mean h hr hjk Z x) ?_
  conv_lhs => arg 2; ext; rw [sum_comm]
  rw [sum_comm]
  simp only [← mul_sum]
  refine le_trans (sum_le_sum fun χ _ =>
    mul_le_mul_of_nonneg_left (list_bound h hr χ) (law_nn _ _)) ?_
  rw [← sum_mul,law_sum V hr.Kpos,one_mul]

end Frag.Mixed
