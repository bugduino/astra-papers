import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
namespace Astra.Isotropy
noncomputable section
open Classical Finset Module Real MeasureTheory MeasureTheory.Measure Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma net_size (S : Finset E) (norm : ∀ x ∈ S, ‖x‖ ≤ 1)
    (gap : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/32 ≤ dist x y) : S.card ≤ 65^finrank ℝ E := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := addHaar
  have hd : (S : Set E).PairwiseDisjoint (fun x => ball x (1/64)) := by
    intro x hx y hy hn
    exact ball_disjoint_ball (le_trans (by norm_num) (gap x hx y hy hn))
  have hs : (⋃ x ∈ S, ball x (1/64)) ⊆ ball (0:E) (65*(1/64)) := by
    apply Set.iUnion₂_subset
    intro x hx
    apply ball_subset_ball'
    rw [dist_zero_right]
    linarith [norm x hx]
  have e := measureReal_mono (μ:=μ) hs measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at e
  simp only [addHaar_real_ball_center μ,sum_const,nsmul_eq_mul] at e
  conv_rhs at e =>
    rw [measureReal_def,addHaar_ball_mul_of_pos μ 0 (by norm_num : (0:ℝ) < 65),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hp : 0 < μ.real (ball 0 (1/64)) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 (by norm_num : (0:ℝ)<1/64)).ne'
      measure_ball_lt_top.ne
  exact_mod_cast le_of_mul_le_mul_right e hp

theorem net (D : Set E) (norm : ∀ x ∈ D, ‖x‖ ≤ 1) :
    ∃ S : Finset E, (↑S : Set E) ⊆ D ∧ S.card ≤ 65^finrank ℝ E ∧
      ∀ x ∈ D, ∃ y ∈ S, dist x y ≤ 1/32 := by
  let good := fun S : Finset E => (↑S : Set E) ⊆ D ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1/32 ≤ dist x y
  let p := fun i => ∃ S : Finset E, S.card = i ∧ good S
  have he : p 0 := ⟨∅,by simp [good]⟩
  let n := 65^finrank ℝ E
  obtain ⟨S,hs,hsub,hgap⟩ := Nat.findGreatest_spec (P:=p) (Nat.zero_le n) he
  refine ⟨S,hsub,net_size S (fun x hx => norm x (hsub hx)) hgap,fun x hx => ?_⟩
  by_contra! h
  have hn : x ∉ S := fun e => by have := h x e; norm_num at this
  have hh : good (insert x S) := by
    constructor
    · rw [coe_insert]; exact Set.insert_subset hx hsub
    intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|ha1 <;> rcases mem_insert.mp hb with rfl|hb1
    · contradiction
    · exact (h b hb1).le
    · rw [dist_comm]; exact (h a ha1).le
    · exact hgap a ha1 b hb1 ab
  have lim := net_size (insert x S) (fun y hy => norm _ (hh.1 hy)) hh.2
  have up := Nat.le_findGreatest (P:=p) lim ⟨_,rfl,hh⟩
  have heq : (insert x S).card = S.card+1 := by simp [hn]
  rw [heq,hs] at up
  exact Nat.not_succ_le_self _ up

#print axioms net
end
end Astra.Isotropy
