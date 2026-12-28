import FragEvent

/-! Removing fragments with small cumulative second-tag mass. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X Y : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  {π f : X → ℝ} {ν : Y → ℝ} {row : X → Finset V}
  {K : Finset V → X × X → ℝ} {q d c t R : ℝ} {N L : ℕ}

def cum (ν : Y → ℝ) (r : Y → Finset V) (s : Y → ℝ) (F : Finset V) (u : ℝ) :=
  mass ν (fun i => r i = F ∧ s i ≤ u)

omit [Fintype V] [DecidableEq V] in
lemma cum_small (hn : ∀ i, 0 ≤ ν i) (r : Y → Finset V) (s : Y → ℝ) (F : Finset V)
    (ht : 0 ≤ t) :
    mass ν (fun i => r i = F ∧ cum ν r s F (s i) < t) ≤ t := by
  let z (i : Y) := if r i = F then ν i else 0
  have hz : ∀ i, 0 ≤ z i := fun i => by unfold z; split <;> simp [hn]
  have he (i : Y) : cum ν r s F (s i) = cdf z s i := by
    refine sum_congr rfl fun a _ => ?_
    by_cases h : s a ≤ s i <;> by_cases k : r a = F <;> simp [z,h,k]
  refine le_trans ?_ (cdf_small hz s ht)
  refine sum_le_sum fun i _ => ?_
  rw [← he]
  by_cases h : cum ν r s F (s i) < t <;> by_cases k : r i = F <;> simp [z,h,k]

lemma light_mass (hn : ∀ i, 0 ≤ ν i) {r : Y → Finset V} (s : Y → ℝ)
    (hr : ∀ i, 0 < ν i → (r i).card ≤ L) (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N) :
    mass ν (fun i => cum ν r s (r i) (s i) < cut N (4*L)) ≤ cut N (2*L) := by
  refine le_trans (mass_cover hn (small V L) (fun F i => r i = F ∧
    cum ν r s F (s i) < cut N (4*L)) (fun i hi hc => ⟨r i, (mem_small _).mpr (hr i hi),rfl,hc⟩)) ?_
  calc
    _ ≤ ∑ _F ∈ small V L, cut N (4*L) := sum_le_sum fun F _ =>
      cum_small hn r s F (cut_pos hN _).le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, show 4*L = 2*L+2*L by omega]
      exact count_cut hN hnv L _

/-- Enough triple mass to be useful to an independently sampled row. -/
def Dense (row : X → Finset V) (f : X → ℝ) (K : Finset V → X × X → ℝ)
    (N L : ℕ) (W : Finset V) (x : X) :=
  ∃ F, F ⊆ row x ∧ F.card ≤ L ∧ cut N (4*L) ≤
    cum (K W) (rem row W) (fun a => f a.2) F (f x)

lemma Tags.fst_event (h : Tags row π f L q d c K) (P : X → Prop) (W : Finset V) :
    Frag.mass (K W) (fun a => P a.1) ≤ Frag.mass π P := by
  rw [mass_ind, mass_ind]
  exact h.fst (ind P) (ind_nn P) W

lemma Tags.snd_event (h : Tags row π f L q d c K) (P : X → Prop) :
    (∑ W, ber q W * Frag.mass (K W) (fun a => P a.2)) ≤ d * Frag.mass π P := by
  simp only [mass_ind]
  exact h.snd (ind P) (ind_nn P)

lemma Tags.dense (h : Tags row π f L q d c K) (hm : ∑ i, π i = 1)
    (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N) (W : Finset V) :
    Frag.mass π (fun x => ¬ Dense row f K N L W x) ≤ (1 - ∑ a, K W a) + cut N (2*L) := by
  have hm' := h.fst_event (Dense row f K N L W) W
  have hlight : Frag.mass (K W) (fun a => ¬ Dense row f K N L W a.1) ≤ cut N (2*L) := by
    refine le_trans (mass_subset (h.nn W) ?_) (light_mass (h.nn W) (fun a => f a.2)
      (r := rem row W) (fun i hi => (h.good W _ hi).size) hN hnv)
    intro a ha hn
    by_contra! hbig
    have hh := h.good W _ ha
    apply hn
    refine ⟨rem row W a, hh.sub, hh.size, hbig.trans ?_⟩
    exact mass_subset (h.nn W) fun i _ hi => ⟨hi.1,hi.2.trans hh.order⟩
  rw [mass_neg (K W) (fun a => Dense row f K N L W a.1)] at hlight
  rw [mass_neg, hm]
  linarith

lemma Tags.dense_mean (h : Tags row π f L q d c K) (hm : ∑ i, π i = 1)
    (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ W, ber q W * Frag.mass π (fun x => ¬ Dense row f K N L W x)) ≤ c + cut N (2*L) := by
  refine le_trans (sum_le_sum fun W _ => mul_le_mul_of_nonneg_left
    (h.dense hm hN hnv W) (ber_nn hq hq1 _)) ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul (f := ber q), ber_sum, one_mul]
  exact add_le_add h.loss le_rfl

lemma tag_factor (hN : 2 ≤ N) (L : ℕ) :
    (2:ℝ)^(L * rounds N) ≤ (N:ℝ)^(3*L) := by
  have hi : 0 < N := by omega
  have hr : 2^(rounds N) ≤ N^3 := by
    rw [rounds, pow_succ]
    have h := Nat.pow_log_le_self 2 hi.ne'
    exact (Nat.mul_le_mul h hN).trans (by
      rw [← pow_two]
      exact Nat.pow_le_pow_right hi (by decide))
  rw [mul_comm L, pow_mul, pow_mul]
  exact_mod_cast Nat.pow_le_pow_left hr L

/-- Lemma ordered-tags, with an explicit finite threshold on qR and the
stronger natural round count floor(log₂ N)+1. -/
theorem ordered_tags_full (h : Cap R π row) (hm : ∑ i, π i = 1)
    (hN : 2 ≤ N) (hnv : Fintype.card V ≤ N)
    (hR : 0 < R) (hq : (rounds N : ℝ) * 2^24 ≤ q*R) (hq1 : q ≤ 1)
    (f : X → ℝ) (L : ℕ) :
    ∃ K, Tags row π f L q ((N:ℝ)^(3*L)) ((rounds N + 1 : ℝ)*tiny L) K ∧
      (∑ W, ber q W * Frag.mass π (fun x => ¬ Dense row f K N L W x)) ≤
        (rounds N + 1 : ℝ)*tiny L + cut N (2*L) := by
  have hq0 : 0 ≤ q := nonneg_of_mul_nonneg_left (le_trans (by positivity) hq) hR
  obtain ⟨K,hK⟩ := ordered_tags h hm (fun x _ => (card_le_univ _).trans hnv) hR hq hq1 f L
  exact ⟨K, hK.weaken h.nn (tag_factor hN _) le_rfl, hK.dense_mean hm hN hnv hq0 hq1⟩

end Frag
