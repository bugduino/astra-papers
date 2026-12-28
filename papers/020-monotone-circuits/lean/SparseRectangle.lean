import SparseSupply
import FragWeakBridge

/-! The projection hypothesis is needed only off the fixed coordinates.
The shattering estimate holds for every spread subprobability, without
a common support size. -/
noncomputable section
namespace Sparse
open Filter Finset Topology
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {α s z ε : ℝ} {u : ℕ}

def toLaw {X : Type} [Fintype X] (P : Comparison.Law X) : Law X :=
  Law.ofMass P.wt P.nn P.total

theorem toLaw_prob {X : Type} [Fintype X] (P : Comparison.Law X) (A : X → Prop) :
    (toLaw P).prob A = Frag.mass P.wt A := by
  simp [toLaw,Law.ofMass,Law.prob,Frag.mass,mul_ite]

theorem off_weak {T : Finset V} {P : Comparison.Law (V → Bool)}
    (hz : 0 ≤ z) (hc : Comparison.Pattern z⁻¹ P T) (u : ℕ) :
    Frag.Weak u 0 (geo z u) P T := by
  intro M hm _ w
  have hh (C) (hC : Disjoint C T) (a) : (toLaw P).prob (fixes C a) ≤ z^C.card := by
    rw [toLaw_prob]
    simpa [fixes] using hc C hC a
  have hh' : Matching u M := ⟨fun E h => ⟨hm.ne E h,hm.size E h⟩,
    fun _ he _ hf h => hm.disj he hf h⟩
  have he := alphabet_and (toLaw P) w hz T hh u M hh' hm.off ∅ w (by simp) (by simp)
  have heq : (fun y => fixes ∅ w y ∧ avoid (agrees w) M y) = Frag.Avoids M w := by
    ext y
    simp [fixes,avoid,Frag.Avoids,agrees,subset_iff]
  rw [toLaw_prob,heq] at he
  norm_num at he
  exact he

theorem rounds_cost (hs : s < α) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n ≤ N →
      (Frag.rounds n:ℝ) * 2^24 ≤ (N:ℝ)^(-s) / 2 * (N:ℝ)^α := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (log_affine (sub_pos.mpr hs) (2^25/Real.log 2) (2^25)),
    eventually_gt_atTop 0] with N h hN
  intro n hn
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hrr : (Frag.rounds n:ℝ) ≤ Frag.rounds N := by
    exact_mod_cast (show Frag.rounds n ≤ Frag.rounds N from Nat.add_le_add_right
      (Nat.log_mono_right hn) 1)
  have hr := hrr.trans (Frag.rounds_logb hN)
  rw [Real.logb,Real.log_mul (by norm_num) hn'.ne',add_div,div_self hlog.ne'] at hr
  rw [sub_eq_add_neg,add_comm α,Real.rpow_add hn'] at h
  rw [div_eq_mul_inv] at hr
  rw [div_eq_mul_inv] at h
  linarith

theorem shatter_uniform (hz : 0 ≤ z) (hu : 0 < u) (hd : geo z u < 1)
    (hs : 0 < s) (hα : s < α) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ N →
      ∀ (μ : Finset V → ℝ), Frag.Spread ((N:ℝ)^α) μ → ∀ T (P : Comparison.Law (V → Bool)),
      Comparison.Pattern z⁻¹ P T →
      Frag.mass μ (fun U => ¬ Frag.Shatter (fun y => 0 < P.wt y) T U) ≤
        4*(N:ℝ)^(1-s*(u+1:ℝ)+ε) := by
  have hd0 : 0 ≤ geo z u := sum_nonneg fun _ _ => pow_nonneg hz _
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually (upper hu hd0 hd hs hε),rounds_cost hα,
    ht.eventually (eventually_gt_atTop (1:ℝ))] with N h hb hn
  intro V _ _ hV μ hμ T P hc
  have hn' : 0 < (N:ℝ) := by linarith
  have hh := Frag.follows_of_sparse (off_weak hz hc u) hd0 le_rfl hd.le
    (S:=fun y => 0 < P.wt y) (fun _ h => h)
    (fun ν hν => (h V (by exact_mod_cast hV) (μ:=ν) hν).1)
  simp only [pow_zero,sub_self,add_zero] at hh
  exact Frag.shatter_spread hh (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hn (neg_neg_of_pos hs)).le
    (by positivity) (by positivity) hμ (by simpa using hb _ hV)

theorem binary_slack (hu : 0 < u) : ∃ z : ℝ, 1/2 < z ∧ z < 1 ∧ geo z u < 1 := by
  obtain ⟨t,ht,ht',hg⟩ := alphabet_slack (b:=2) le_rfl u
  norm_num at ht' hg
  refine ⟨t⁻¹,?_,?_,hg⟩
  · rw [← one_div]
    exact one_div_lt_one_div_of_lt ht ht'
  · have hh := (geo_mono (inv_pos.mpr ht).le (show 1 ≤ u from hu)).trans_lt hg
    simpa [geo] using hh

theorem rectangle (α : ℝ) (ha : 0 < α) :
    ∃ z : ℝ, 1/2 < z ∧ z < 1 ∧
    ∀ᶠ N : ℕ in atTop, ∀ {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]
    (π : Comparison.Law X) (row : X → Finset V), Fintype.card V ≤ N →
    Frag.Cap ((N:ℝ)^α) π.wt row → ∀ (T : Finset V) (P : Comparison.Law (V → Bool)),
    Comparison.Pattern z⁻¹ P T →
    ∃ x, 0 < π.wt x ∧ Frag.Shatter (fun y => 0 < P.wt y) T (row x) := by
  have hs : 0 < α/2 := by linarith
  obtain ⟨u,hu⟩ := exists_nat_gt (2/(α/2))
  have hu' : 0 < u := by exact_mod_cast (show (0:ℝ) < u from (by positivity : 0 < 2/(α/2)).trans hu)
  obtain ⟨z,hz,hz',hg⟩ := binary_slack hu'
  refine ⟨z,hz,hz',?_⟩
  have he : 0 < -(1-α/2*((u:ℝ)+1)+1) := by linarith [(div_lt_iff₀ hs).mp hu]
  have hev := (tendsto_rpow_neg_atTop he).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  simp only [neg_neg] at hev
  filter_upwards [shatter_uniform (by linarith : 0 ≤ z) hu' hg hs (by linarith : α/2 < α)
    zero_lt_one,tendsto_natCast_atTop_atTop.eventually hev] with N h hε
  intro V X _ _ _ π row hV hc T P hp
  have hb := h V hV _ hc.push_spread T P hp
  rw [Frag.push_event] at hb
  by_contra! hfail
  have hh : (∑ x, π.wt x) ≤ Frag.mass π.wt
      (fun x => ¬ Frag.Shatter (fun y => 0 < P.wt y) T (row x)) := by
    refine sum_le_sum fun x _ => ?_
    split
    · exact le_rfl
    · rename_i h'
      exact le_of_not_gt (fun hx => h' (hfail x hx))
  rw [π.total] at hh
  linarith

end Sparse
