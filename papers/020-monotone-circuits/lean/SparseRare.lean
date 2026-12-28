import SparseRectangle

/-! Removing all words that realize a rare nonempty pattern costs at most
exp(2N/N⁴)−1. Counting every set of labelled pairs also counts inconsistent
records, which realize the empty event. -/
noncomputable section
namespace Sparse
open Filter Finset Topology
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ} {z z' : ℝ}

def Ample (N : ℕ) (P : Comparison.Law (V → Bool)) (U : Finset V) :=
  ∀ C ⊆ U, ∀ w : V → Bool,
    ((N:ℝ)^(4*C.card))⁻¹ ≤ Frag.mass P.wt (fixes C w)

def Common (N : ℕ) (P : Comparison.Law (V → Bool)) (y : V → Bool) :=
  ∀ D ⊆ Frag.pointers y, ((N:ℝ)^(4*D.card))⁻¹ ≤
    Frag.mass P.wt (fun x => D ⊆ Frag.pointers x)

theorem common_mass (P : Comparison.Law (V → Bool)) (hV : Fintype.card V ≤ N) (hn : 0 < N) :
    2 - Real.exp (2*(N:ℝ)^(-(3:ℝ))) ≤ Frag.mass P.wt (Common N P) := by
  let bad (D : Finset (V × Bool)) (y : V → Bool) :=
    D ⊆ Frag.pointers y ∧
    Frag.mass P.wt (fun x => D ⊆ Frag.pointers x) < ((N:ℝ)^(4*D.card))⁻¹
  let x := ((N:ℝ)^4)⁻¹
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hx : 0 ≤ x := by unfold x; positivity
  have hu : Frag.mass P.wt (fun y => ¬Common N P y) ≤ ∑ D, Frag.mass P.wt (bad D) := by
    refine Frag.mass_cover P.nn univ bad ?_
    intro y _ h
    unfold Common at h
    push_neg at h
    obtain ⟨D,hd,hb⟩ := h
    exact ⟨D,mem_univ _,hd,hb⟩
  have hD (D : Finset (V × Bool)) :
      Frag.mass P.wt (bad D) + (if D = ∅ then 1 else 0) ≤ x^D.card := by
    by_cases he : D = ∅
    · subst D
      simp [bad,Frag.mass,P.total]
    rw [if_neg he,add_zero]
    by_cases hb : Frag.mass P.wt (fun y => D ⊆ Frag.pointers y) < ((N:ℝ)^(4*D.card))⁻¹
    · have hh := Frag.mass_subset (P:=bad D) (Q:=fun y => D ⊆ Frag.pointers y)
        P.nn (fun _ _ h => h.1)
      simpa only [x,inv_pow,← pow_mul] using hh.trans hb.le
    · unfold Frag.mass at hb; simpa [bad,hb,Frag.mass] using pow_nonneg hx D.card
  have hs := sum_le_sum (s:=univ) (fun D _ => hD D)
  rw [sum_add_distrib] at hs
  have hh : (∑ D : Finset (V × Bool), x^D.card) = (x+1)^(Fintype.card V * 2) := by
    simpa using Frag.binom (univ : Finset (V × Bool)) x 1
  rw [hh] at hs
  have he : (x+1)^(Fintype.card V * 2) ≤ Real.exp (2*(N:ℝ)^(-(3:ℝ))) := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
    have hV' : (Fintype.card V:ℝ) ≤ N := by exact_mod_cast hV
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV' (by norm_num : (0:ℝ) ≤ 2))
      hx).trans ?_
    rw [Real.rpow_neg hn'.le,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    unfold x
    exact le_of_eq (by field_simp; ring)
  simp only [sum_ite_eq',mem_univ,if_true] at hs
  rw [Frag.mass_neg,P.total] at hu
  linarith

theorem common_large (hz : 0 < z) (hz' : z < z') :
    ∀ᶠ N : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
      Fintype.card V ≤ N → ∀ P : Comparison.Law (V → Bool),
      z/z' ≤ Frag.mass P.wt (Common N P) := by
  have hpos := hz.trans hz'
  have he : 1 < 2 - z/z' := by linarith [(div_lt_one hpos).mpr hz']
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3)).const_mul 2).rexp
  simp only [mul_zero,Real.exp_zero] at ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (ht.eventually (gt_mem_nhds he)),
    eventually_gt_atTop 0] with N h hn
  intro V _ _ hV P
  exact le_trans (by linarith) (common_mass P hV hn)

theorem common_law (P : Comparison.Law (V → Bool)) (hz : 0 < z) (hz' : z < z')
    (hc : Comparison.Pattern z⁻¹ P ∅) (h : z/z' ≤ Frag.mass P.wt (Common N P)) :
    ∃ Q : Comparison.Law (V → Bool), Comparison.Pattern z'⁻¹ Q ∅ ∧
      ∀ U, Frag.Shatter (fun y => 0 < Q.wt y) ∅ U → Ample N P U := by
  have hpos := hz.trans hz'
  have hh := (div_pos hz hpos).trans_le h
  let Q := Frag.given P (Common N P) hh
  refine ⟨Q,?_,?_⟩
  · intro C hC w
    by_cases he : C = ∅
    · subst C; simp [Frag.mass,Q.total]
    have hcap := hc C hC w
    rw [inv_pow,inv_inv] at hcap ⊢
    change Frag.mass (Frag.restrict P.wt (Common N P)) _ ≤ _
    rw [Frag.restrict_mass,div_le_iff₀ hh]
    refine le_trans (Frag.mass_subset P.nn (fun _ _ hx => hx.2)) (hcap.trans ?_)
    rw [← div_le_iff₀' (pow_pos hpos _),← div_pow]
    refine le_trans ?_ h
    simpa using pow_le_pow_of_le_one (div_pos hz hpos).le
      ((div_lt_one hpos).mpr hz').le (show 1 ≤ C.card from card_pos.mpr (nonempty_iff_ne_empty.mpr he))
  · intro U hu C hC w
    obtain ⟨y,hy,hwy⟩ := hu w
    have hy' : Common N P y := by
      change 0 < Frag.restrict P.wt (Common N P) y at hy
      unfold Frag.restrict at hy
      split at hy
      · assumption
      · exact (lt_irrefl _ hy).elim
    have ha := hy' (Comparison.record C w) ((Comparison.record_iff C y w).mpr
      (fun i hi => hwy i (by simpa using hC hi)))
    rw [Comparison.card_record] at ha
    simpa only [Comparison.record_iff,fixes] using ha

theorem ample_shatters (hn : 0 < N) (P : Comparison.Law (V → Bool)) (U : Finset V)
    (h : Ample N P U) : Frag.Shatter (fun y => 0 < P.wt y) ∅ U := by
  intro w
  obtain ⟨y,hy,hwy⟩ := Frag.mass_pos ((show 0 < ((N:ℝ)^(4*U.card))⁻¹ by positivity).trans_le
    (h U Subset.rfl w))
  exact ⟨y,hy,fun i hi => hwy i (mem_sdiff.mp hi).1⟩

end Sparse
