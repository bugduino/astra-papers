import FragMix

/-! States of the two-tag process. In each round shrink the new
intersection immediately to the part of its second tag outside the
accumulated mask. This subset of the intersection still suffices as a
witness, so no additional state for the fragment is required. -/

noncomputable section
namespace Frag
open Finset
variable {V X I : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I]
  {row : X → Finset V} {π f : X → ℝ} {μ : I → ℝ} {x : I → X × X}
  {W : Finset V} {p q R b e : ℝ} {j L r : ℕ}

def rem (row : X → Finset V) (W : Finset V) (a : X × X) := row a.2 \ W

structure Good (row : X → Finset V) (π f : X → ℝ) (W : Finset V) (j : ℕ) (a : X × X) : Prop where
  left : 0 < π a.1
  right : 0 < π a.2
  order : f a.2 ≤ f a.1
  sub : rem row W a ⊆ row a.1
  size : (rem row W a).card ≤ j

omit [Fintype V] [Fintype X] in
lemma Good.weaken {a : X × X} (h : Good row π f W j a) {W' : Finset V}
    (hw : W ⊆ W') (hj : j ≤ L) : Good row π f W' L a := by
  have hs : rem row W' a ⊆ rem row W a := fun _ hi => mem_sdiff.mpr
    ⟨(mem_sdiff.mp hi).1, fun h' => (mem_sdiff.mp hi).2 (hw h')⟩
  exact ⟨h.left,h.right,h.order,hs.trans h.sub,(card_le_card hs).trans (h.size.trans hj)⟩

/-- The state may have multiple atoms with identical tags. -/
structure State (R : ℝ) (row : X → Finset V) (π f : X → ℝ) (W : Finset V)
    (j : ℕ) (μ : I → ℝ) (x : I → X × X) : Prop where
  cap : Cap R μ (fun i => row (x i).1)
  good : ∀ i, 0 < μ i → Good row π f W j (x i)

def nextLaw (μ : I → ℝ) (x : I → X × X) (row : X → Finset V) (W : Finset V)
    (p : ℝ) (f : X → ℝ) (b : ℝ) (j : ℕ) :=
  step μ (fun i => rem row W (x i)) p (fun i => f (x i).2) b j

def nextTags (x : I → X × X) (a : I × I) := ((x a.1).1, (x a.2).2)

omit [Fintype V] [Fintype X] in
lemma State.frag (h : State R row π f W j μ x) : Cap R μ (fun i => rem row W (x i)) :=
  h.cap.shrink fun i hi => (h.good i hi).sub

omit [Fintype V] [Fintype X] in
lemma State.next (h : State R row π f W j μ x) (hp : 0 < p) (b : ℝ) (B : Finset V) :
    State R row π f (W ∪ B) (j/2) (nextLaw μ x row W p f b j B) (nextTags x) := by
  refine ⟨⟨step_nn h.frag hp B, ?_⟩, ?_⟩
  · intro T
    have hh := step_row (f := fun i => f (x i).2) (j := j) (b := b) h.frag hp B
      (g := fun i => if T ⊆ row (x i).1 then 1 else 0)
      (by intro i; dsimp; split <;> norm_num)
    simpa only [nextTags, nextLaw, mul_ite, mul_one, mul_zero] using
      hh.trans (by simpa only [mul_ite, mul_one, mul_zero] using h.cap.cap T)
  · intro a ha
    obtain ⟨hi,hk,hf,hs,hj⟩ := step_pos h.frag hp ha
    have hsub : rem row (W ∪ B) (nextTags x a) ⊆ rem row W (x a.1) ∩ rem row W (x a.2) := by
      intro v hv
      have hv' := mem_sdiff.mp hv
      have hB := fun hB => hv'.2 (mem_union.mpr (Or.inr hB))
      have ht : v ∈ rem row W (x a.2) := mem_sdiff.mpr
        ⟨hv'.1, fun hw => hv'.2 (mem_union.mpr (Or.inl hw))⟩
      exact mem_inter.mpr ⟨(mem_union.mp (hs ht)).resolve_left hB, ht⟩
    exact ⟨(h.good _ hi).left, (h.good _ hk).right, hf.trans (h.good _ hi).order,
      (hsub.trans inter_subset_left).trans (h.good _ hi).sub, (card_le_card hsub).trans hj⟩

/-- K is the joint law of the future mask and the two final tags, before
conditioning on the mask. Row domination is pointwise in that mask. -/
structure Joint (row : X → Finset V) (π f : X → ℝ) (W : Finset V) (j L r : ℕ)
    (μ : I → ℝ) (x : I → X × X) (q b e : ℝ) (K : Finset V → X × X → ℝ) : Prop where
  nn : ∀ U a, 0 ≤ K U a
  good : ∀ U a, 0 < K U a → Good row π f (W ∪ U) L a
  fst : ∀ (g : X → ℝ), (∀ i, 0 ≤ g i) → ∀ U,
    (∑ a, K U a * g a.1) ≤ ber q U * ∑ i, μ i * g (x i).1
  snd : ∀ (g : X → ℝ), (∀ i, 0 ≤ g i) →
    (∑ U, ∑ a, K U a * g a.2) ≤ (b⁻¹)^r * ∑ i, μ i * g (x i).2
  cost : (∑ i, μ i) - (∑ U, ∑ a, K U a) ≤ r * e + fee b L j

lemma State.stop (h : State R row π f W j μ x) (hj : j ≤ L)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) (he : 0 ≤ e) (r : ℕ) :
    ∃ K, Joint row π f W j L r μ x q b e K := by
  classical
  refine ⟨fun U a => ber q U * push μ x a, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun U a => mul_nonneg (ber_nn hq hq1 _) (push_nn h.cap.nn _ _)
  · intro U a ha
    obtain ⟨i,hi,rfl⟩ := push_pos (pos_of_mul_pos_right ha (ber_nn hq hq1 _))
    exact (h.good _ hi).weaken subset_union_left hj
  · intro g _ U
    simp only [mul_assoc, ← mul_sum]
    exact le_of_eq (congrArg (ber q U * ·) (push_sum μ x (fun a => g a.1)))
  · intro g hg
    simp only [mul_assoc, ← mul_sum, ← sum_mul (f := ber q), ber_sum, one_mul]
    rw [push_sum μ x (fun a => g a.2)]
    exact le_mul_of_one_le_left (sum_nonneg fun i _ => mul_nonneg (h.cap.nn _) (hg _))
      (one_le_pow₀ (one_le_inv₀ hb |>.mpr hb1))
  · simp only [← mul_sum, push_mass, ← sum_mul, ber_sum, one_mul, sub_self,
      fee, max_eq_left hj, add_zero]
    positivity

lemma split_rate (hp : 0 < p) (hq1 : q ≤ 1) (hr : ((r:ℝ)+1)*p ≤ q) :
    p ≤ 1 ∧ ∃ q', 0 ≤ q' ∧ q' ≤ 1 ∧ r*p ≤ q' ∧ p*(1-q')+q'=q := by
  have hpq : p ≤ q := by nlinarith [(show (0:ℝ) ≤ r by positivity)]
  have hp1 := hpq.trans hq1
  refine ⟨hp1, ?_⟩
  rcases hp1.eq_or_lt with h|h
  · have he := hpq.antisymm (hq1.trans_eq h.symm)
    refine ⟨0,le_rfl,by norm_num,?_,by simpa using he⟩
    linarith
  have ht := sub_pos.mpr h
  refine ⟨(q-p)/(1-p), div_nonneg (sub_nonneg.mpr hpq) ht.le,
    (div_le_one ht).mpr (by linarith), (le_div_iff₀ ht).mpr ?_, ?_⟩
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ r by positivity) (sq_nonneg p)]
  · field_simp; ring

end Frag
