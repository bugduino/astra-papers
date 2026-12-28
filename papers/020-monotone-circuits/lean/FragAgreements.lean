import FragPost
import FragProjection

/-! Agreement masks under the full reference law, and after conditioning
a word distribution satisfying the mask condition. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {q r C : ℝ} {P Q : Law (V → B)} {T : Finset V}

def agreeSet (w : V → B) (z : Mark V B) := z.1.filter fun i => z.2 i = w i

lemma uniform_spec (w : V → B) (T : Finset V) :
    mass (Law.uniform (V → B)).wt (fun y => ∀ i ∈ T, y i = w i) =
      ((Fintype.card B : ℝ)^T.card)⁻¹ := by
  let D (i : V) := if i ∈ T then ({w i} : Finset B) else univ
  have he : (univ.filter fun y : V → B => ∀ i ∈ T, y i = w i) = Fintype.piFinset D := by
    ext y
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    exact ⟨fun h i => by by_cases hi : i ∈ T <;> simp [D,hi,h],
      fun h i hi => by simpa [D,hi] using h i⟩
  have hc : (∏ i, (D i).card) = (Fintype.card B)^Tᶜ.card := by
    rw [← prod_mul_prod_compl T]
    have h1 : (∏ i ∈ T, (D i).card) = 1 := prod_eq_one fun i hi => by simp [D,hi]
    rw [h1,one_mul,← prod_const]
    exact prod_congr rfl fun i hi => by simp [D,mem_compl.mp hi]
  rw [uniform_mass,he,Fintype.card_piFinset,hc,Fintype.card_fun,
    show Fintype.card V = Tᶜ.card + T.card by rw [card_compl,Nat.sub_add_cancel (card_le_univ _)],
    pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  field_simp

lemma reference_agrees (hr : 0 < r) (w : V → B) :
    push (refWt r) (agreeSet w) = ber (r / Fintype.card B) := by
  apply by_contains
  intro T
  rw [push_event,ber_contains (by positivity),div_pow,div_eq_mul_inv,← uniform_spec w T,
    ← ber_contains hr T]
  unfold mass
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun W _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have he : T ⊆ agreeSet w (W,y) ↔ T ⊆ W ∧ ∀ i ∈ T, y i = w i := by
    exact ⟨fun h => ⟨fun i hi => (mem_filter.mp (h hi)).1,
      fun i hi => (mem_filter.mp (h hi)).2⟩,
      fun h _ hi => mem_filter.mpr ⟨h.1 hi,h.2 _ hi⟩⟩
  by_cases hw : T ⊆ W <;> by_cases hy : ∀ i ∈ T, y i = w i <;>
    simp [he,hw,hy,refWt,Law.uniform]

omit [DecidableEq B] [Nonempty B] in
/-- Joint weights after a change of measure on words. -/
theorem Mask.reweight (h : Mask r P T) (hc : 0 ≤ C)
    (hd : ∀ y, Q.wt y ≤ C * P.wt y) :
    ∃ K : Mark V B → (V → B) → ℝ, (∀ z y, 0 ≤ K z y) ∧ (∀ y, ∑ z, K z y = Q.wt y) ∧
      (∀ z, ∑ y, K z y ≤ (2*C) * refWt r z) ∧ (∀ z y, 0 < K z y → agrees T z y) := by
  obtain ⟨K,hn,hm,hc',ha⟩ := h
  let d (y : V → B) := Q.wt y / P.wt y
  have hnn (y : V → B) : 0 ≤ d y := div_nonneg (Q.nn _) (P.nn _)
  have he (y : V → B) : d y ≤ C := by
    rcases (P.nn y).eq_or_lt with hz|hh
    · simpa [d,← hz] using hc
    exact (div_le_iff₀ hh).mpr (hd y)
  refine ⟨fun z y => d y * K z y, fun z y => mul_nonneg (hnn _) (hn _ _),?_,?_,?_⟩
  · intro y
    rw [← mul_sum,hm]
    rcases (P.nn y).eq_or_lt with hz|hh
    · have hq := hd y
      rw [← hz,mul_zero] at hq ⊢
      exact le_antisymm (Q.nn _) hq
    · exact div_mul_cancel₀ _ hh.ne'
  · intro z
    refine le_trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (he y) (hn z y)) ?_
    rw [← mul_sum,mul_comm (2:ℝ) C,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc' z) hc
  · exact fun z y h => ha z y (pos_of_mul_pos_right h (hnn _))

theorem Mask.agreement (h : Mask r P T) (hr : 0 < r) (hc : 0 ≤ C)
    (hd : ∀ y, Q.wt y ≤ C * P.wt y) (w : V → B) :
    ∃ K : Finset V → (V → B) → ℝ, (∀ W y, 0 ≤ K W y) ∧ (∀ y, ∑ W, K W y = Q.wt y) ∧
      (∀ W, ∑ y, K W y ≤ (2*C) * ber (r/Fintype.card B) W) ∧
      (∀ W y, 0 < K W y → ∀ i ∈ W \ T, y i = w i) := by
  obtain ⟨M,hn,hm,hl,ha⟩ := h.reweight hc hd
  refine ⟨fun W y => push (fun z => M z y) (agreeSet w) W,
    fun W y => push_nn (fun z => hn z y) _ _,?_,?_,?_⟩
  · intro y
    rw [push_mass,hm]
  · intro W
    rw [← reference_agrees hr w]
    unfold push
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun z _ => ?_
    by_cases hz : agreeSet w z = W <;> simp [hz,hl]
  · intro W y hy i hi
    obtain ⟨z,hz,rfl⟩ := push_pos hy
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    exact (ha z y hz i (mem_sdiff.mpr ⟨h3,h2⟩)).trans h4

end Frag
