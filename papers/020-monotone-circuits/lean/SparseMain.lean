import SparseOptimum
import SparseSharp
import SparseRectangle

/-! Theorem 4.1. The suprema are taken after optimizing the two joint
laws separately for each source. The lower bounds have explicit positive
constants independent of N, including at the transition sw = 1. -/
noncomputable section
namespace Sparse
open Filter Finset Topology
variable {V : Type} [Fintype V] [DecidableEq V] {s z ε : ℝ} {w : ℕ}

theorem threshold {c : ℝ} (hc : 0 < c) (hz : 0 < z) (h1 : z < 1)
    (h : 1 < (c+1)*z) : ∃ w : ℕ, 0 < w ∧ 1 ≤ c*geo z w ∧ ∀ j < w, c*geo z j < 1 := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hz.le h1
  have he : 0 < ((c+1)*z-1)/(c*z) := div_pos (sub_pos.mpr h) (by positivity)
  have he' : ∃ n, 1 ≤ c*geo z n := by
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
    have hh := (lt_div_iff₀ (by positivity : 0 < c*z)).mp hn
    refine ⟨n,?_⟩
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h1)
    linarith [congrArg (fun x => c*x) (geo_id z n)]
  have hw := Nat.find_spec he'
  refine ⟨Nat.find he',?_,hw,fun j hj => lt_of_not_ge (Nat.find_min he' hj)⟩
  apply Nat.pos_of_ne_zero
  intro hf
  rw [hf] at hw
  norm_num [geo] at hw

theorem binary_threshold (hz : 1/2 < z) (h1 : z < 1) :
    ∃ w : ℕ, 0 < w ∧ 1 ≤ geo z w ∧ ∀ j < w, geo z j < 1 := by
  simpa only [one_mul] using threshold zero_lt_one (by linarith : 0 < z) h1 (by linarith)

theorem sandwich {X : Type} {P : X → Prop} {f : X → ℝ} {a b : ℝ}
    (hu : ∀ x, P x → f x ≤ b) (hl : ∃ x, P x ∧ a ≤ f x) :
    a ≤ sSup (f '' {x | P x}) ∧ sSup (f '' {x | P x}) ≤ b := by
  obtain ⟨x,hx,h⟩ := hl
  have he : f x ∈ f '' {x | P x} := ⟨x,hx,rfl⟩
  have hb : ∀ y ∈ f '' {x | P x}, y ≤ b := by
    rintro _ ⟨x,hx,rfl⟩
    exact hu x hx
  exact ⟨h.trans (le_csSup ⟨b,hb⟩ he),csSup_le ⟨_,he⟩ hb⟩

def worstEntropy (V : Type) [Fintype V] [DecidableEq V] (z q : ℝ) :=
  sSup ((fun μ => minEntropy μ q) '' {μ : Law (Finset V) | LocalCap μ id z})

def worstError (V : Type) [Fintype V] [DecidableEq V] (z q : ℝ) :=
  sSup ((fun μ => minError μ q) '' {μ : Law (Finset V) | LocalCap μ id z})

theorem min_lower (hz : 1/2 < z) (h1 : z < 1) (hw : 0 < w) (hgeo : 1 ≤ geo z w)
    (hs : 0 < s) (hn : 2*w ≤ Fintype.card V) :
    let N := (Fintype.card V:ℝ)
    ∃ μ : Law (Finset V), LocalCap μ id z ∧
      N^(1-s*w)/(2*w) ≤ minEntropy μ (N^(-s)) ∧
      N^(min 0 (1-s*w))/(4*w) ≤ minError μ (N^(-s)) := by
  intro N
  let q := N^(-s)
  have hn' : 1 < N := by unfold N; exact_mod_cast (show 1 < Fintype.card V by omega)
  have hq : 0 < q := Real.rpow_pos_of_pos (by linarith : 0 < N) _
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn' (neg_neg_of_pos hs)
  obtain ⟨μ,hμ,h⟩ := sharp_lower (Ω:=Finset V × Finset V) hz h1 hw hgeo hs hn
  refine ⟨μ,hμ,?_,?_⟩
  · obtain ⟨M,hM,hmin⟩ := (entropy_min μ hq hq').1
    change Plan μ M at hM
    have hj : Joint μ M := ⟨hM.nn,hM.row⟩
    have hh := (h hj.law Prod.fst Prod.snd hj.first).2 (hj.error.trans hM.zero)
    rw [hj.second] at hh
    exact hh.trans hmin.le
  · obtain ⟨M,hM,hmin⟩ := (error_min μ hq hq').1
    change Exact μ q M at hM
    have hh := (h hM.1.law Prod.fst Prod.snd hM.1.first).1
      (by rw [hM.1.second]; exact hM.2)
    exact hh.trans (hM.1.error.trans hmin).le

theorem sharp (hz : 1/2 < z) (h1 : z < 1) (hw : 0 < w)
    (hgeo : 1 ≤ geo z w) (hmin : ∀ j < w, geo z j < 1)
    (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = N →
      let q := (N:ℝ)^(-s)
      ((N:ℝ)^(1-s*w)/(2*w) ≤ worstEntropy V z q ∧
        worstEntropy V z q ≤ (N:ℝ)^(1-s*w+ε)) ∧
      ((N:ℝ)^(min 0 (1-s*w))/(4*w) ≤ worstError V z q ∧
        worstError V z q ≤ min 1 ((N:ℝ)^(1-s*w+ε))) := by
  filter_upwards [sharp_upper hz h1 hw hgeo hmin hs hε,
    eventually_ge_atTop (2*w)] with N hu hn
  intro V _ _ hV q
  have hn' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hq : 0 < q := Real.rpow_pos_of_pos (by linarith : 0 < (N:ℝ)) _
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn' (neg_neg_of_pos hs)
  have hh (μ) (hc : LocalCap μ id z) := min_upper hq hq' (hu V hV μ hc)
  have hl := min_lower hz h1 hw hgeo hs (show 2*w ≤ Fintype.card V by omega)
  rw [hV] at hl
  obtain ⟨μ,hμ,hH,hE⟩ := hl
  exact ⟨sandwich (fun ν hν => (hh ν hν).1) ⟨μ,hμ,hH⟩,
    sandwich (fun ν hν => (hh ν hν).2) ⟨μ,hμ,hE⟩⟩

theorem high_power (hs : 0 < s) {A : ℝ} (hA : 0 < A) :
    ∃ z₀ : ℝ, 1/2 < z₀ ∧ z₀ < 1 ∧
    ∀ᶠ N : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ N →
      ∀ z ≤ z₀, 1/2 < z → ∀ μ : Law (Finset V), LocalCap μ id z →
      Nonempty (Coupling μ ((N:ℝ)^(-s)) ((N:ℝ)^(-A))) := by
  obtain ⟨u,hu⟩ := exists_nat_gt ((2+A)/s)
  have hu' : 0 < u := by
    exact_mod_cast (show (0:ℝ) < u from (by positivity : 0 < (2+A)/s).trans hu)
  obtain ⟨t,ht,ht',hg⟩ := binary_slack hu'
  have ht0 : 0 ≤ t := by linarith
  have hd : 0 ≤ geo t u := sum_nonneg fun _ _ => pow_nonneg ht0 _
  refine ⟨t,ht,ht',?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (upper hu' hd hg hs zero_lt_one),
    eventually_gt_atTop 0] with N h hN
  intro V _ _ hV z hzt hz μ hc
  have hct : LocalCap μ id t := fun X Z hd =>
    (hc X Z hd).trans (pow_le_pow_left₀ (by linarith) hzt _)
  have he := h V (by exact_mod_cast hV) (μ:=μ) (avoidmatch μ id ht0 hct u)
  exact Coupling.weaken he.1 (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN) (by linarith [(div_lt_iff₀ hs).mp hu]))

end Sparse
