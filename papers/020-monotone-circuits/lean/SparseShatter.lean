import SparseRare

/-! Upper half of Theorem 5.1, with the exponent loss quantified by an
arbitrary positive ε. Rates R may be larger than N^α. -/
noncomputable section
namespace Sparse
open Filter Finset Topology
variable {α z ε : ℝ} {w u : ℕ}

theorem geo_slack (hg : geo z u < 1) : ∃ t, z < t ∧ geo t u < 1 := by
  have hc : Continuous (fun x : ℝ => geo x u) :=
    continuous_finset_sum _ (fun j _ => continuous_id.pow _)
  have he : ∀ᶠ t : ℝ in 𝓝[>] z, geo t u < 1 :=
    (hc.continuousWithinAt : ContinuousWithinAt (fun x : ℝ => geo x u)
      (Set.Ioi z) z).eventually (gt_mem_nhds hg)
  obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨t,ht',ht⟩

theorem ample_upper (hz : 0 < z) (hu : 0 < u) (hg : geo z u < 1)
    (ha : 0 < α) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ N →
      ∀ (R : ℝ), (N:ℝ)^α ≤ R → ∀ (μ : Finset V → ℝ), Frag.Spread R μ →
      ∀ P : Comparison.Law (V → Bool), Comparison.Pattern z⁻¹ P ∅ →
      Frag.mass μ (fun U => ¬ Ample N P U) ≤ (N:ℝ)^(1-α*((u:ℝ)+1)+ε) := by
  obtain ⟨t,ht,ht'⟩ := geo_slack hg
  let δ := min (α/2) (ε/(4*((u:ℝ)+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have hs : 0 < α - δ := by linarith [show δ ≤ α/2 from min_le_left _ _]
  have hα : α - δ < α := by linarith
  have hpow : 1 - (α-δ)*((u:ℝ)+1) + ε/4 < 1 - α*((u:ℝ)+1) + ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4*((u:ℝ)+1))).mp
      (show δ ≤ ε/(4*((u:ℝ)+1)) from min_le_right _ _)
    linarith
  filter_upwards [common_large hz ht,shatter_uniform (hz.trans ht).le hu ht' hs hα
    (by linarith : 0 < ε/4),tendsto_natCast_atTop_atTop.eventually (absorb_power hpow 4),
    eventually_gt_atTop 0] with N h h' h'' hn
  intro V _ _ hV R hR μ hμ P hc
  have hweak : Frag.Spread ((N:ℝ)^α) μ := by
    refine ⟨hμ.nn,fun C => (hμ.cap C).trans ?_⟩
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hR _)
  obtain ⟨Q,hQ,hamp⟩ := common_law P hz ht hc (h V hV P)
  refine le_trans (Frag.mass_subset hμ.nn ?_) ((h' V hV μ hweak ∅ Q hQ).trans h'')
  exact fun U _ hu hsh => hu (hamp U hsh)

theorem shatter_upper (hz : 1/2 < z) (h1 : z < 1)
    (hw : 0 < w) (hgeo : 1 ≤ geo z w) (hmin : ∀ j < w, geo z j < 1)
    (ha : 0 < α) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ N →
      ∀ (R : ℝ), (N:ℝ)^α ≤ R → ∀ (μ : Finset V → ℝ), Frag.Spread R μ →
      ∀ P : Comparison.Law (V → Bool), Comparison.Pattern z⁻¹ P ∅ →
      Frag.mass μ (fun U => ¬ Frag.Shatter (fun y => 0 < P.wt y) ∅ U) ≤
        Frag.mass μ (fun U => ¬ Ample N P U) ∧
      Frag.mass μ (fun U => ¬ Ample N P U) ≤ (N:ℝ)^(min 0 (1-α*w)+ε) := by
  have hn : 0 < z := by linarith
  have hw' : 1 < w := by
    by_contra! h
    have hh : geo z 1 = z := by simp [geo]
    linarith [geo_mono hn.le h]
  filter_upwards [ample_upper hn (by omega : 0 < w-1) (hmin _ (by omega)) ha he,
    eventually_gt_atTop 0] with N h hN
  intro V _ _ hV R hR μ hμ P hc
  refine ⟨Frag.mass_subset hμ.nn (fun U _ h => mt (ample_shatters hN P U) h),?_⟩
  rcases le_total (1-α*w) 0 with hh | hh
  · rw [min_eq_right hh]
    simpa [Nat.cast_sub hw] using h V hV R hR μ hμ P hc
  · rw [min_eq_left hh,zero_add]
    refine (Frag.mass_le hμ.nn _).trans (hμ.mass_le_one.trans ?_)
    exact Real.one_le_rpow (by exact_mod_cast hN) he.le

theorem small_bad (ha : 0 < α) {A : ℝ} (hA : 0 < A) :
    ∃ z : ℝ, 1/2 < z ∧ z < 1 ∧
    ∀ᶠ N : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V ≤ N →
      ∀ (R : ℝ), (N:ℝ)^α ≤ R → ∀ (μ : Finset V → ℝ), Frag.Spread R μ →
      ∀ P : Comparison.Law (V → Bool), Comparison.Pattern z⁻¹ P ∅ →
      Frag.mass μ (fun U => ¬ Ample N P U) ≤ (N:ℝ)^(-A) := by
  obtain ⟨u,hu⟩ := exists_nat_gt ((2+A)/α)
  have hu' : 0 < u := by
    exact_mod_cast (show (0:ℝ) < u from (by positivity : 0 < (2+A)/α).trans hu)
  obtain ⟨z,hz,hz',hg⟩ := binary_slack hu'
  refine ⟨z,hz,hz',?_⟩
  filter_upwards [ample_upper (by linarith : 0 < z) hu' hg ha zero_lt_one,
    eventually_gt_atTop 0] with N h hN
  intro V _ _ hV R hR μ hμ P hc
  exact (h V hV R hR μ hμ P hc).trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN) (by linarith [(div_lt_iff₀ ha).mp hu]))

end Sparse
