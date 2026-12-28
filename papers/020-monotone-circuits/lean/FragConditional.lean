import FragIterate

/-! Disintegration of the joint law and numerical tail bounds. -/
noncomputable section
namespace Frag
open Finset
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]
  {row : X → Finset V} {π f : X → ℝ} {K : Finset V → X × X → ℝ}
  {q R b e : ℝ} {j L r : ℕ}

def cond (q : ℝ) (K : Finset V → X × X → ℝ) (U : Finset V) (a : X × X) :=
  K U a / ber q U

/-- The fragment component of a triple is implicit: rem row U a. -/
structure Tags (row : X → Finset V) (π f : X → ℝ) (L : ℕ)
    (q d cost : ℝ) (κ : Finset V → X × X → ℝ) : Prop where
  nn : ∀ U a, 0 ≤ κ U a
  good : ∀ U a, 0 < κ U a → Good row π f U L a
  fst : ∀ (g : X → ℝ), (∀ i, 0 ≤ g i) → ∀ U,
    (∑ a, κ U a * g a.1) ≤ ∑ i, π i * g i
  snd : ∀ (g : X → ℝ), (∀ i, 0 ≤ g i) →
    (∑ U, ber q U * ∑ a, κ U a * g a.2) ≤ d * ∑ i, π i * g i
  loss : (∑ U, ber q U * (1 - ∑ a, κ U a)) ≤ cost

lemma Joint.condition (h : Joint row π f ∅ j L r π (fun i => (i,i)) q b e K)
    (hn : ∀ i, 0 ≤ π i) (hm : ∑ i, π i = 1) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    Tags row π f L q ((b⁻¹)^r) (r*e + fee b L j) (cond q K) := by
  have he (U : Finset V) (a : X × X) : ber q U * cond q K U a = K U a := by
    unfold cond
    rcases (ber_nn hq hq1 U).eq_or_lt with hh|hh
    · have hU := h.fst (fun _ => 1) (fun _ => zero_le_one) U
      simp only [← hh, mul_one, zero_mul] at hU
      rw [← hh, zero_mul]
      exact le_antisymm (h.nn _ _) ((single_le_sum (f := K U)
        (fun i _ => h.nn _ i) (mem_univ a)).trans hU)
    · rw [mul_div_cancel₀ _ hh.ne']
  refine ⟨fun U a => div_nonneg (h.nn _ _) (ber_nn hq hq1 _), ?_, ?_, ?_, ?_⟩
  · intro U a ha
    have hh := (h.nn U a).lt_of_ne (by
      intro hh
      simp [cond, ← hh] at ha)
    simpa using h.good U a hh
  · intro g hg U
    rcases (ber_nn hq hq1 U).eq_or_lt with hh|hh
    · simpa [cond, ← hh] using sum_nonneg (s := univ) (f := fun i => π i * g i)
        (fun i _ => mul_nonneg (hn _) (hg _))
    apply le_of_mul_le_mul_left _ hh
    simp only [mul_sum _ _ (ber q U), ← mul_assoc, he]
    simpa only [mul_sum _ _ (ber q U), ← mul_assoc] using h.fst g hg U
  · intro g hg
    simp only [mul_sum _ _ (ber q _), ← mul_assoc, he]
    simpa only [← mul_assoc] using h.snd g hg
  · simp only [mul_sub, mul_one, sum_sub_distrib, ber_sum, mul_sum, he]
    simpa only [hm] using h.cost

lemma Tags.weaken {d d' cost cost' : ℝ} (h : Tags row π f L q d cost K)
    (hn : ∀ i, 0 ≤ π i) (hd : d ≤ d') (hc : cost ≤ cost') :
    Tags row π f L q d' cost' K :=
  ⟨h.nn,h.good,h.fst, fun g hg => (h.snd g hg).trans
    (mul_le_mul_of_nonneg_right hd (sum_nonneg fun _ _ => mul_nonneg (hn _) (hg _))),
    h.loss.trans hc⟩

lemma Tags.mass {d cost : ℝ} (h : Tags row π f L q d cost K)
    (hm : ∑ i, π i = 1) (U : Finset V) : (∑ a, K U a) ≤ 1 := by
  simpa only [mul_one, hm] using h.fst (fun _ => 1) (fun _ => zero_le_one) U

lemma Tags.cap {d cost : ℝ} (h : Tags row π f L q d cost K)
    (hs : Cap R π row) (U : Finset V) : Cap R (K U) (rem row U) := by
  have hf : Cap R (K U) (fun a => row a.1) := by
    refine ⟨h.nn U, fun T => ?_⟩
    have hh := h.fst (fun i => if T ⊆ row i then 1 else 0)
      (fun i => by dsimp; split <;> norm_num) U
    simp only [mul_ite, mul_one, mul_zero] at hh
    exact hh.trans (hs.cap T)
  exact hf.shrink fun i hi => (h.good U i hi).sub

lemma fee_le (hb : tiny L ≤ b) (j : ℕ) : fee b L j ≤ tiny L / 20 := by
  have hbt : 0 < b := (tiny_pos _).trans_le hb
  refine (sub_le_self _ (tail_nonneg hbt _)).trans ?_
  have h1 := tiny_mono (show L ≤ 5*L by omega)
  have h2 := tiny_mono (show L + L ≤ 6*L by omega)
  rw [tiny_add] at h2
  have h3 : b⁻¹ * tiny (6*L) ≤ tiny L := by
    rw [inv_mul_eq_div, div_le_iff₀ hbt]
    exact h2.trans (mul_le_mul_of_nonneg_left hb (tiny_pos _).le)
  unfold tailCost
  linarith [tiny_pos L]

lemma tiny_le_one (L : ℕ) : tiny L ≤ 1 := by simpa [tiny] using tiny_mono (Nat.zero_le L)

/-- Two tags with no score restriction. Expected loss is at most 2^-L/20,
including L=0. -/
theorem two_tags (h : Cap R π row) (hm : ∑ i, π i = 1)
    (hj : ∀ x, 0 < π x → (row x).card ≤ j)
    (hR : 0 < R) (hq : (rounds j : ℝ) * 2^24 ≤ q*R) (hq1 : q ≤ 1) (L : ℕ) :
    ∃ κ, Tags row π (fun _ => 0) L q 1 (tiny L/20) κ := by
  have hq0 : 0 ≤ q := nonneg_of_mul_nonneg_left (le_trans (by positivity) hq) hR
  obtain ⟨K,hK⟩ := joint_tags h hj hR hq hq1 (f := fun _ => 0) (b := 1) (e := 0)
    (Or.inr ⟨rfl,rfl,fun _ _ => rfl⟩) zero_lt_one le_rfl L
  refine ⟨_, (hK.condition h.nn hm hq0 hq1).weaken h.nn (by simp) ?_⟩
  simpa using fee_le (tiny_le_one L) j

theorem ordered_tags (h : Cap R π row) (hm : ∑ i, π i = 1)
    (hj : ∀ x, 0 < π x → (row x).card ≤ j)
    (hR : 0 < R) (hq : (rounds j : ℝ) * 2^24 ≤ q*R) (hq1 : q ≤ 1)
    (f : X → ℝ) (L : ℕ) :
    ∃ κ, Tags row π f L q ((2:ℝ)^(L * rounds j)) ((rounds j + 1 : ℝ)*tiny L) κ := by
  have hq0 : 0 ≤ q := nonneg_of_mul_nonneg_left (le_trans (by positivity) hq) hR
  obtain ⟨K,hK⟩ := joint_tags h hj hR hq hq1 (f := f) (b := tiny L) (e := tiny L)
    (Or.inl le_rfl) (tiny_pos _) (tiny_le_one _) L
  refine ⟨_, (hK.condition h.nn hm hq0 hq1).weaken h.nn (by simp [tiny, pow_mul]) ?_⟩
  linarith [fee_le (le_refl (tiny L)) j, tiny_pos L]

end Frag
