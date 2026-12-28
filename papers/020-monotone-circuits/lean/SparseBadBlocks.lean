import SparseShatter
import SparseSharp

/-! Lower half of Theorem 5.1. The source is shared by both tests.
Each disjoint block receives the largest permissible equal weight,
with the remaining probability on the empty set. -/
noncomputable section
namespace Sparse
open Filter Finset Topology
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {R α z : ℝ} {w : ℕ}

def toComp {X : Type} [Fintype X] (P : Law X) : Comparison.Law X :=
  ⟨P.mass,P.mass_nn,P.mass_sum⟩

theorem toComp_mass {X : Type} [Fintype X] (P : Law X) (A : X → Prop) :
    Frag.mass (toComp P).wt A = P.prob A := (Law.prob_mass P A).symm

def encode (S : Finset V) (i : V) := decide (i ∈ S)

theorem encode_cap {Y : Law (Finset V)} (hc : LocalCap Y id z) :
    Comparison.Pattern z⁻¹ (toComp (Y.map encode)) ∅ := by
  intro C _ a
  let X := C.filter (fun i => a i = true)
  let Z := C.filter (fun i => ¬a i = true)
  have he : X.card + Z.card = C.card := filter_card_add_filter_neg_card_eq_card _
  have hd : Disjoint X Z := disjoint_left.mpr fun _ hi hj =>
    (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hh := hc X Z hd
  rw [he] at hh
  rw [inv_pow,inv_inv,toComp_mass]
  refine le_trans (Y.prob_mono (A:=fun S => fixes C a (encode S)) ?_) hh
  intro S hs
  constructor
  · intro i hi
    have h := (hs i (mem_filter.mp hi).1).trans (mem_filter.mp hi).2
    exact of_decide_eq_true h
  · exact disjoint_left.mpr fun i hi hS =>
      (mem_filter.mp hi).2 ((hs i (mem_filter.mp hi).1).symm.trans (decide_eq_true hS))

theorem encode_avoids (Y : Law (Finset V)) {M : Finset (Finset V)}
    (ha : Y.prob (avoid id M) = 1) (E : Finset V) (he : E ∈ M) :
    ¬Frag.Shatter (fun y => 0 < (toComp (Y.map encode)).wt y) ∅ E := by
  let P := toComp (Y.map encode)
  let A (y : V → Bool) := ∀ F ∈ M, ¬fixes F (fun _ => true) y
  have hA : Frag.mass P.wt A = 1 := by
    unfold P
    rw [toComp_mass]
    have hEq : (fun S : Finset V => A (encode S)) = avoid id M := by
      ext S
      simp [A,fixes,encode,avoid,subset_iff]
    change Y.prob (fun S => A (encode S)) = 1
    rwa [hEq]
  intro hs
  obtain ⟨y,hy,hE⟩ := hs (fun _ => true)
  have hnot : ¬A y := fun h => h E he (fun i hi => hE i (by simpa using hi))
  have hle : P.wt y ≤ Frag.mass P.wt (fun y => ¬A y) := by
    unfold Frag.mass
    refine le_trans (b:=@ite ℝ (¬A y) (Classical.propDecidable _) (P.wt y) 0) (by simp [hnot]) ?_
    exact single_le_sum (f:=fun y => @ite ℝ (¬A y) (Classical.propDecidable _) (P.wt y) 0)
      (fun i _ => by dsimp only; split <;> simp [P.nn]) (mem_univ y)
  rw [Frag.mass_neg,hA,P.total,sub_self] at hle
  exact not_lt.mpr hle hy


theorem spread_blocks (hw : 0 < w) (hR : 1 ≤ R)
    {M : Finset (Finset V)} (hM : Blocks w M) (hm : 0 < M.card) :
    ∃ μ : Finset V → ℝ, Frag.Spread R μ ∧ ∑ E, μ E = 1 ∧
      Frag.mass μ (· ∈ M) = min ((M.card:ℝ)*(R^w)⁻¹) 1 := by
  let a := min ((R^w)⁻¹) (M.card:ℝ)⁻¹
  have hr : 0 < R := by linarith
  have hm' : (0:ℝ) < M.card := by exact_mod_cast hm
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : M.card*a = min ((M.card:ℝ)*(R^w)⁻¹) 1 := by
    unfold a; rw [mul_min_of_nonneg _ _ hm'.le, mul_inv_cancel₀ hm'.ne']
  have ht' : M.card*a ≤ 1 := ht.trans_le (min_le_right _ _)
  let μ (E : Finset V) := (if E ∈ M then a else 0) + (if E = ∅ then 1-M.card*a else 0)
  have hne : ∅ ∉ M := by
    intro he
    have hh := hM.1 _ he
    simp at hh; omega
  have hsum : ∑ E, μ E = 1 := by
    simp [μ,sum_add_distrib,← sum_filter]
  refine ⟨μ,⟨?_,?_⟩,hsum,?_⟩
  · intro E
    unfold μ
    split_ifs <;> linarith
  · intro C
    by_cases hc : C = ∅
    · subst C; simp [hsum]
    have hsmall (E : Finset V) :
        (if C ⊆ E then μ E else 0) = (if E ∈ M ∧ C ⊆ E then a else 0) := by
      by_cases he : E = ∅
      · subst E; simp [hc]
      by_cases h : C ⊆ E <;> simp [μ,he,h]
    simp only [hsmall,←sum_filter,sum_const,nsmul_eq_mul]
    let F := univ.filter (fun E => E ∈ M ∧ C ⊆ E)
    by_cases hf : F = ∅
    · change (F.card:ℝ) * a ≤ _
      rw [hf,card_empty,Nat.cast_zero,zero_mul]
      positivity
    obtain ⟨E,he⟩ := nonempty_iff_ne_empty.mpr hf
    obtain ⟨hem,hce⟩ := (mem_filter.mp he).2
    have hf' : F ⊆ {E} := by
      intro G hg
      obtain ⟨hgm,hcg⟩ := (mem_filter.mp hg).2
      by_cases h : G = E
      · exact mem_singleton.mpr h
      exfalso
      exact hc (disjoint_self.mp ((hM.2 G hgm E hem h).mono hcg hce))
    have hcard : F.card ≤ 1 := by simpa using card_le_card hf'
    have hcw := (card_le_card hce).trans (hM.1 E hem).le
    refine (mul_le_of_le_one_left ha (by exact_mod_cast hcard : (F.card:ℝ) ≤ 1)).trans ?_
    refine le_trans (min_le_left _ _) ?_
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR hcw)
  · rw [←ht,Frag.mass]
    trans ∑ E, if E ∈ M then μ E else 0
    · exact sum_congr rfl fun E _ => by by_cases h : E ∈ M <;> simp [h]
    rw [←sum_filter]
    have h : univ.filter (fun E => E ∈ M) = M := by ext; simp
    rw [h]
    have hh (E) (hE : E ∈ M) : μ E = a := by
      have hn : E ≠ ∅ := by rintro rfl; contradiction
      simp [μ,hE,hn]
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul]

theorem shatter_lower (hz : 1/2 < z) (h1 : z < 1)
    (hw : 0 < w) (hgeo : 1 ≤ geo z w) (ha : 0 < α)
    (hn : 2*w ≤ Fintype.card V) :
    let N := Fintype.card V
    ∃ (P : Comparison.Law (V → Bool)) (μ : Finset V → ℝ),
      Comparison.Pattern z⁻¹ P ∅ ∧ Frag.Spread ((N:ℝ)^α) μ ∧ ∑ E, μ E = 1 ∧
      (N:ℝ)^(min 0 (1-α*w))/(2*w) ≤
        Frag.mass μ (fun U => ¬ Frag.Shatter (fun y => 0 < P.wt y) ∅ U) ∧
      Frag.mass μ (fun U => ¬ Frag.Shatter (fun y => 0 < P.wt y) ∅ U) ≤
        Frag.mass μ (fun U => ¬ Ample N P U) := by
  intro N
  obtain ⟨Y,M,hY,hM,he,havoid⟩ := lower_example V hz h1 hw hgeo
  have hn' : 0 < N := by unfold N; omega
  have hn'' : 1 ≤ (N:ℝ) := by exact_mod_cast hn'
  have hm : 0 < M.card := by rw [he]; exact Nat.div_pos (by omega) hw
  obtain ⟨μ,hμ,ht,hb⟩ := spread_blocks hw (Real.one_le_rpow hn'' ha.le) hM hm
  let P := toComp (Y.map encode)
  refine ⟨P,μ,encode_cap hY,hμ,ht,?_,Frag.mass_subset hμ.nn
    (fun U _ h => mt (ample_shatters hn' P U) h)⟩
  refine le_trans ?_ (Frag.mass_subset (P:=fun E => E ∈ M) hμ.nn
    (fun E _ h => encode_avoids Y havoid E h))
  rw [hb,he]
  refine le_min ?_ ?_
  · rw [div_le_iff₀ (by positivity : 0 < 2*(w:ℝ)),mul_comm _ (2*(w:ℝ)),←inv_pow,
      ←Real.rpow_neg (by positivity : 0 ≤ (N:ℝ))]
    exact (Real.rpow_le_rpow_of_exponent_le hn'' (min_le_right (0:ℝ) _)).trans (scale_floor hw hn α)
  · rw [div_le_iff₀ (by positivity : 0 < 2*(w:ℝ))]
    have hh := Real.rpow_le_rpow_of_exponent_le hn'' (min_le_left (0:ℝ) (1-α*w))
    rw [Real.rpow_zero] at hh
    linarith [show 1 ≤ (w:ℝ) by exact_mod_cast hw]

end Sparse
