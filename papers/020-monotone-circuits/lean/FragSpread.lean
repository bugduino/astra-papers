import FragConditional
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Section 3: posterior fragmentation and its size-zero version. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]
  {row : X → Finset V} {π : X → ℝ} {μ : Finset V → ℝ}
  {q R s : ℝ} {j L : ℕ}

lemma rounds_logb {N : ℕ} (hN : 0 < N) : (rounds N : ℝ) ≤ Real.logb 2 (2*N) := by
  have hh : Real.logb 2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [Real.logb_mul (by norm_num) (by positivity), hh, rounds, Nat.cast_add,
    Nat.cast_one, add_comm]
  simpa using Real.natLog_le_logb N 2

lemma Cap.push_spread (h : Cap R π row) : Spread R (push π row) := by
  refine ⟨push_nn h.nn _, fun T => ?_⟩
  have hh := push_sum π row (fun F => if T ⊆ F then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at hh
  exact hh.le.trans (h.cap T)

/-- A retained law is not required to be normalized. -/
structure Fragments (R : ℝ) (row : X → Finset V) (π : X → ℝ) (L : ℕ)
    (W : Finset V) (ρ : Finset V → ℝ) : Prop where
  spread : Spread R ρ
  mass : 3/4 ≤ ∑ F, ρ F
  support : ∀ F, 0 < ρ F → Disjoint F W ∧ F.card ≤ L ∧ ∃ x, 0 < π x ∧ row x ⊆ F ∪ W

def fail (q : ℝ) (P : Finset V → Prop) :=
  ∑ W : Finset V, if P W then 0 else ber q W

omit [DecidableEq V] in
lemma markov (hq : 0 ≤ q) (hq1 : q ≤ 1) {P : Finset V → Prop}
    {loss : Finset V → ℝ} {c : ℝ}
    (hn : ∀ W, 0 ≤ loss W)
    (h : ∀ W, ¬ P W → c ≤ loss W) :
    c * fail q P ≤ ∑ W, ber q W * loss W := by
  unfold fail
  rw [mul_sum]
  refine sum_le_sum fun W _ => ?_
  split
  · rw [mul_zero]
    exact mul_nonneg (ber_nn hq hq1 _) (hn W)
  · rename_i hW
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (h W hW) (ber_nn hq hq1 _)

omit [Fintype V] [Fintype X] in
lemma Good.support {f : X → ℝ} {W : Finset V} {a : X × X} (h : Good row π f W L a) :
    Disjoint (rem row W a) W ∧ (rem row W a).card ≤ L ∧
      ∃ x, 0 < π x ∧ row x ⊆ rem row W a ∪ W := by
  refine ⟨disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2,h.size,a.2,h.right,?_⟩
  intro v hv
  by_cases hh : v ∈ W
  · exact mem_union.mpr (Or.inr hh)
  · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hv,hh⟩))

/-- The probability statement for arbitrary indexed rows and an arbitrary
initial support-size cap j, even if the ground set is much larger. -/
theorem fragmentation (h : Cap R π row) (hm : ∑ i, π i = 1)
    (hj : ∀ x, 0 < π x → (row x).card ≤ j)
    (hR : 0 < R) (hq : (rounds j : ℝ) * 2^24 ≤ q*R) (hq1 : q ≤ 1) (L : ℕ) :
    fail q (fun W => ∃ ρ, Fragments R row π L W ρ) ≤ tiny L := by
  have hq0 : 0 ≤ q := nonneg_of_mul_nonneg_left (le_trans (by positivity) hq) hR
  obtain ⟨κ,hκ⟩ := two_tags h hm hj hR hq hq1 L
  have hbound := markov (P := fun W => ∃ ρ, Fragments R row π L W ρ)
    (loss := fun W => 1 - ∑ a, κ W a) hq0 hq1
    (fun W => sub_nonneg.mpr (hκ.mass hm W)) (c := 1/4) (by
      intro W hn
      by_contra! hsmall
      apply hn
      refine ⟨push (κ W) (rem row W), (hκ.cap h W).push_spread, ?_, ?_⟩
      · rw [push_mass]
        linarith
      · intro F hF
        obtain ⟨a,ha,rfl⟩ := push_pos hF
        exact (hκ.good W a ha).support)
  linarith only [hbound, hκ.loss, tiny_pos L]

/-- Lemma spread-frag of Section 3 with explicit absolute constant 2^25
in front of log₂(2N). L may even be zero. -/
theorem spread_frag (h : Spread R μ) (hm : ∑ i, μ i = 1)
    (hs : 0 < s) (hs1 : s < 1) (L : ℕ) (hL : L < Fintype.card V)
    (hr : 2^25 * Real.logb 2 (2 * Fintype.card V) ≤ s * R) :
    fail (s/2) (fun W => ∃ ρ, Fragments R id μ L W ρ) ≤ tiny L := by
  have hh := rounds_logb (Nat.zero_lt_of_lt hL)
  have hc : (rounds (Fintype.card V) : ℝ) * 2^24 ≤ s/2 * R := by linarith
  have hr' : 0 < R := pos_of_mul_pos_right (lt_of_lt_of_le
    (by unfold rounds; positivity) hc) (by positivity)
  exact fragmentation ⟨h.nn,h.cap⟩ hm (fun x _ => card_le_univ x) hr' hc (by linarith) L

def Hit (row : X → Finset V) (π : X → ℝ) (W : Finset V) :=
  ∃ x, 0 < π x ∧ row x ⊆ W

/-- The size-zero posterior reaches a full witness with probability at
least 0.95. Only the cap j on supported rows enters the budget. -/
theorem hit (h : Cap R π row) (hm : ∑ i, π i = 1)
    (hj : ∀ x, 0 < π x → (row x).card ≤ j)
    (hR : 0 < R) (hq : (rounds j : ℝ) * 2^24 ≤ q*R) (hq1 : q ≤ 1) :
    fail q (Hit row π) ≤ 1/20 := by
  have hq0 : 0 ≤ q := nonneg_of_mul_nonneg_left (le_trans (by positivity) hq) hR
  obtain ⟨κ,hκ⟩ := two_tags h hm hj hR hq hq1 0
  have hbound := markov (P := Hit row π) (loss := fun W => 1 - ∑ a, κ W a) hq0 hq1
    (fun W => sub_nonneg.mpr (hκ.mass hm W)) (c := 1) (by
      intro W hn
      by_contra! hsmall
      obtain ⟨a,ha⟩ := pos_sum (show 0 < ∑ a, κ W a by linarith)
      obtain ⟨_,hs,i,hi,hw⟩ := (hκ.good W a ha).support
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs), empty_union] at hw
      exact hn ⟨i,hi,hw⟩)
  simpa [tiny] using hbound.trans hκ.loss

end Frag
