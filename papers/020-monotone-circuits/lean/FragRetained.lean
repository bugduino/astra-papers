import FragGroup

/-! The retained family in the unordered two-tag lemma. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] {π : X → ℝ}
  {row : X → Finset V} {K : Finset V → X × X → ℝ} {R q : ℝ} {N L : ℕ}

def Supports (R : ℝ) (P : Finset V → Prop) :=
  ∃ μ, Spread R μ ∧ (∑ x, μ x = 1) ∧ ∀ x, 0 < μ x → P x

lemma cap_supports {G : X → Prop} (h : Cap R π row) (hR : 0 < R)
    (hm : 1/2 ≤ mass π G) {P : Finset V → Prop} (hg : ∀ i, G i → P (row i)) :
    Supports (R/2) P := by
  have hc := cap_restrict h hR (by norm_num : (0:ℝ) < 1/2) (by norm_num) hm
  rw [← div_eq_mul_one_div] at hc
  refine ⟨push (restrict π G) row, hc.push_spread, ?_, ?_⟩
  · rw [push_mass, restrict_sum (lt_of_lt_of_le (by norm_num) hm)]
  · intro F hF
    obtain ⟨i,hi,rfl⟩ := push_pos hF
    exact hg i (restrict_pos h.nn hi).2

def retained (row : X → Finset V) (K : Finset V → X × X → ℝ)
    (N L : ℕ) (W F : Finset V) :=
  cut N (4*L) ≤ mass (K W) (fun a => rem row W a = F)

lemma retained_support (h : Tags row π (fun _ => 0) L q 1 (tiny L/20) K)
    (hN : 2 ≤ N) {W F : Finset V} (hr : retained row K N L W F) :
    F.card ≤ L ∧ Disjoint F W ∧ ∃ x, 0 < π x ∧ row x \ W = F := by
  obtain ⟨a,ha,rfl⟩ := mass_pos ((cut_pos hN _).trans_le hr)
  have hg := h.good W _ ha
  exact ⟨hg.size,hg.support.1,a.2,hg.right,rfl⟩

lemma retained_loss (h : Tags row π (fun _ => 0) L q 1 (tiny L/20) K)
    (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N) (W : Finset V) :
    1 - mass (K W) (fun a => retained row K N L W (rem row W a)) ≤
      (1 - ∑ a, K W a) + cut N (2*L) := by
  have hh := light_mass (h.nn W) (fun _ => 0) (r := rem row W)
    (fun i hi => (h.good W _ hi).size) hN hnv
  have hl : mass (K W) (fun a => ¬ retained row K N L W (rem row W a)) ≤ cut N (2*L) := by
    refine le_trans (mass_subset (h.nn W) ?_) hh
    intro a _ ha
    simpa [retained,cum] using ha
  rw [mass_neg (K W) (fun a => retained row K N L W (rem row W a))] at hl
  linarith

lemma cut_tiny (hN : 2 ≤ N) (L : ℕ) : cut N (2*L) ≤ tiny L := by
  have h : (2:ℝ) ≤ N := by exact_mod_cast hN
  exact inv_anti₀ (by positivity : 0 < (2:ℝ)^L)
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show L ≤ 2*L by omega)).trans
      (pow_le_pow_left₀ (by norm_num) h _))

/-- The expected uncovered row mass and the probability that the retained
fragments do not support spread R/2. All constants are uniform. -/
theorem two_tags_full (h : Cap R π row) (hm : ∑ i, π i = 1)
    (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N) (hR : 0 < R)
    (hq : (rounds N : ℝ) * 2^24 ≤ q*R) (hq1 : q ≤ 1) (L : ℕ) :
    ∃ K, Tags row π (fun _ => 0) L q 1 (tiny L/20) K ∧
      (∑ W, ber q W * mass π (fun x => ¬ ∃ F, retained row K N L W F ∧ F ⊆ row x)) ≤
        tiny L + cut N (2*L) ∧
      fail q (fun W => Supports (R/2) (retained row K N L W)) ≤ 3 * tiny L := by
  have hq0 : 0 ≤ q := nonneg_of_mul_nonneg_left (le_trans (by positivity) hq) hR
  obtain ⟨K,hK⟩ := two_tags h hm (fun x _ => (card_le_univ _).trans hnv) hR hq hq1 L
  refine ⟨K,hK,?_,?_⟩
  · refine le_trans ?_ ((hK.dense_mean hm hN hnv hq0 hq1).trans
      (add_le_add (by linarith [tiny_pos L]) le_rfl))
    refine sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (mass_subset h.nn ?_) (ber_nn hq0 hq1 _)
    intro x _ hn hd
    obtain ⟨F,hF,_,ht⟩ := hd
    exact hn ⟨F, by simpa [retained,cum] using ht,hF⟩
  · let G (W : Finset V) (a : X × X) := retained row K N L W (rem row W a)
    have hbound := markov (P := fun W => Supports (R/2) (retained row K N L W))
      (loss := fun W => 1 - mass (K W) (G W)) hq0 hq1
      (fun W => sub_nonneg.mpr ((mass_le (hK.nn W) _).trans (hK.mass hm W))) (c := 1/2)
      (by
        intro W hn
        by_contra! hsmall
        exact hn (cap_supports (hK.cap h W) hR (G := G W) (by linarith) (fun _ hi => hi)))
    have hh := hbound.trans (sum_le_sum fun W _ =>
      mul_le_mul_of_nonneg_left (retained_loss hK hN hnv W) (ber_nn hq0 hq1 _))
    simp only [mul_add, sum_add_distrib, ← sum_mul (f := ber q), ber_sum, one_mul] at hh
    linarith only [hh,hK.loss,cut_tiny hN L,tiny_pos L]

end Frag
