import SparseExponential
/-! An exponential sum over all matchings. On independent observations
the sum is small in expectation. On coupled observations any one
matching, including an adaptively selected one, gives a lower bound. -/
noncomputable section
namespace Sparse
open Finset
open Real (exp log)
variable {V : Type*} [Fintype V] [DecidableEq V]
  {p t L d a : ℝ} {μ : Law (Finset V)} {u r : ℕ}

abbrev ArrayOn (V : Type*) (r : ℕ) := Fin r → Finset V

def iid (m : Finset V → ℝ) (x : ArrayOn V r) := ∏ i, m (x i)

omit [DecidableEq V] in
theorem iid_sum (r : ℕ) (m : Finset V → ℝ) :
    (∑ x : ArrayOn V r, iid m x) = (∑ w, m w)^r := (Fintype.sum_pow m r).symm

omit [DecidableEq V] in
theorem iid_test (r : ℕ) (m G : Finset V → ℝ) :
    (∑ x : ArrayOn V r, iid m x * ∏ i, G (x i)) = (∑ w, m w * G w)^r := by
  simp only [iid,← prod_mul_distrib]
  exact (Fintype.sum_pow (fun w => m w * G w) r).symm

def smallSets (V : Type*) [Fintype V] (u : ℕ) :=
  univ.filter (fun F : Finset V => F.card ≤ u)

theorem smallSets_card (V : Type*) [Fintype V] [DecidableEq V] (u : ℕ) :
    (smallSets V u).card ≤ (u+1)*(Fintype.card V+1)^u := by
  let B (i) := powersetCard i (univ : Finset V)
  have he : smallSets V u ⊆ (range (u+1)).biUnion B := by
    intro F hF
    exact mem_biUnion.mpr ⟨F.card,mem_range.mpr (Nat.lt_succ.mpr (mem_filter.mp hF).2),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  conv_rhs => rw [← card_range (u+1)]
  refine sum_le_card_nsmul (range (u+1)) (fun j => (B j).card) ((Fintype.card V+1)^u) (fun j hj => ?_)
  unfold B
  simp only [card_powersetCard,card_univ]
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
    (pow_le_pow_right₀ (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))))

def matchings (V : Type*) [Fintype V] (u : ℕ) := by
  classical
  exact ((smallSets V u).powerset.filter (Matching u) : Finset (Finset (Finset V)))

omit [DecidableEq V] in
theorem mem_matching (M : Finset (Finset V)) :
    M ∈ matchings V u ↔ Matching u M := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
    ⟨mem_powerset.mpr (fun F hf => mem_filter.mpr ⟨mem_univ _,(h.1 F hf).2⟩),h⟩⟩

namespace Tilt
variable (A : Tilt p μ)

def score (t L a : ℝ) (x : ArrayOn V r) (M : Finset (Finset V)) :=
  (r:ℝ)*a*M.card + ∑ i, A.tested t L M (x i)

def partition (t L a : ℝ) (u : ℕ) (x : ArrayOn V r) :=
  ∑ M ∈ matchings V u, exp (A.score t L a x M)

theorem partition_pos (t L a : ℝ) (u : ℕ) (x : ArrayOn V r) :
    0 < A.partition t L a u x :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨∅,(mem_matching _).mpr (by simp [Matching])⟩

theorem score_le (t L a : ℝ) (x : ArrayOn V r) (M) (hm : Matching u M) :
    A.score t L a x M ≤ log (A.partition t L a u x) := by
  rw [← Real.exp_le_exp,Real.exp_log (A.partition_pos _ _ _ _ x)]
  exact single_le_sum (fun _ _ => (Real.exp_pos _).le) ((mem_matching M).mpr hm)

theorem score_expect (r : ℕ) (ht : 0 < t) (ht1 : t < 1)
    (hL : 0 ≤ L) (hd : Avoids μ d u) (M) (hm : Matching u M) (a : ℝ) :
    (∑ x : ArrayOn V r, iid (A.weight t) x * exp (A.score t L a x M)) ≤
      ((exp a * (d+exp (-L)))^r)^M.card := by
  let G := fun w => exp (A.tested t L M w)
  have hn := sum_nonneg (s:=univ) (fun w _ => mul_nonneg (A.weight_nn ht ht1 w)
    (Real.exp_pos (A.tested t L M w)).le)
  calc
    _ = exp ((r:ℝ)*a*M.card) * (∑ w, A.weight t w * G w)^r := by
      rw [← iid_test,mul_sum]
      exact sum_congr rfl fun x _ => by
        unfold score G
        rw [Real.exp_add,Real.exp_sum,mul_left_comm]
    _ ≤ exp ((r:ℝ)*a*M.card) * ((d+exp (-L))^M.card)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (A.tested_exp ht ht1 hL hd M hm) r)
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_comm _ (M.card : ℝ),Real.exp_nat_mul,Real.exp_nat_mul,mul_pow,mul_pow,
        ← pow_mul,← pow_mul (d+exp (-L)),← pow_mul (d+exp (-L))]
      ring_nf

theorem partition_bound (r : ℕ) (ht : 0 < t) (ht1 : t < 1)
    (hL : 0 ≤ L) (hd : Avoids μ d u) (hd' : 0 ≤ d) (a : ℝ) :
    (∑ x : ArrayOn V r, iid (A.weight t) x * A.partition t L a u x) ≤
      exp (((smallSets V u).card:ℝ)*(exp a * (d+exp (-L)))^r) := by
  classical
  let q := (exp a * (d+exp (-L)))^r
  have hq : 0 ≤ q := by unfold q; positivity
  unfold partition
  simp only [mul_sum]
  rw [sum_comm]
  apply (sum_le_sum (s:=matchings V u)
    (fun M hm => A.score_expect r ht ht1 hL hd M ((mem_matching _).mp hm) a)).trans
  calc
    _ ≤ ∑ M ∈ (smallSets V u).powerset, q^M.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pow_nonneg hq _)
    _ = (q+1)^(smallSets V u).card := by simpa using Frag.binom (smallSets V u) q 1
    _ ≤ (exp q)^(smallSets V u).card :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp q) _
    _ = _ := (Real.exp_nat_mul _ _).symm

end Tilt
end Sparse
