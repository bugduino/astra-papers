import Routes
import RepairRank
namespace Astra.Finite
noncomputable section
open Classical Finset Module Submodule BlockIntersection
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {R k h d z r : ℕ}

lemma score_dim {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (V : L → Submodule ℝ M) (X : Submodule ℝ M) (hx : 0 ≤ score V X) :
    Fintype.card L * finrank ℝ X ≤ 2*∑ i, finrank ℝ (V i) := by
  have he : ∑ i, dim (V i ⊓ X) ≤ ∑ i, dim (V i) :=
    sum_le_sum fun i _ => Int.ofNat_le.mpr (finrank_mono inf_le_left)
  unfold score at hx
  have hb : (Fintype.card L : ℤ)*dim X ≤ 2*∑ i, dim (V i) := by linarith
  unfold dim at hb
  exact_mod_cast hb

theorem many_views [Nonempty L] {U : Space I}
    (p : L → J → I) (labels : I → Fin d → L)
    (inc : ∀ i j, i ∈ Set.range (p (labels i j)))
    (sampled : Samples labels R R h) (dist : Apart U h) (hu : R ≤ finrank ℝ U) :
    ∃ W : Space I, W ≤ U ∧ finrank ℝ W = R ∧
      Fintype.card L * R ≤ 2*∑ i, finrank ℝ (W.map (readList (p i))) := by
  obtain ⟨W,hw,hd⟩ := exact_dim U hu
  let A := fun i => view W (p i)
  have hlo : ∀ i, finrank ℝ (A i) ≤ R := by
    intro i
    exact (finrank_le _).trans (by rw [Subspace.dual_finrank_eq,hd])
  obtain ⟨H,hH,hi⟩ := choose_space A R hlo
  have hz : score A ⊥ = 0 := by unfold score; simp_rw [inf_bot_eq]; simp [dim]
  have lt : R ≤ finrank ℝ H := by
    apply le_of_not_gt
    intro hsmall
    have hc := (sample_bound hi d ⊤ le_top).trans
      (mul_le_mul_of_nonneg_left (show dim (⊤ : Submodule ℝ (Dual ℝ W)) - dim H ≤ R by
        have := finrank_le (⊤ : Submodule ℝ (Dual ℝ W))
        rw [Subspace.dual_finrank_eq,hd] at this
        unfold dim; omega) (by positivity))
    have hm := sampled W hd A hlo H hH hc
    obtain ⟨x,hx,hx',hex⟩ := escape H (by omega)
    have hin : (univ.filter fun i => x i ≠ 0) ⊆
        (univ.filter fun i => Marked A H (labels i)) := by
      intro i ho
      refine mem_filter.mpr ⟨mem_univ _,coord W i,fun e => (mem_filter.mp ho).2 (hex i e),?_⟩
      intro j
      exact mem_sup_left (in_view W (inc i j))
    exact not_lt_of_ge ((dist _ (hw hx) hx').trans (card_le_card hin)) hm
  refine ⟨W,hw,hd,(Nat.mul_le_mul_left _ lt).trans ?_⟩
  have hq := score_dim A H (hz.ge.trans (hi _))
  simpa only [A,view_dim] using hq

def cutRows (B : Raw I z) (p : J → I) : Raw J z := fun i => readList p (B i)
lemma cut_span {W : Space I} {B : Raw I z} (sub : W ≤ span ℝ (Set.range B))
    (p : J → I) : W.map (readList p) ≤ span ℝ (Set.range (cutRows B p)) := by
  apply map_le_iff_le_comap.mpr
  apply sub.trans
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact subset_span ⟨i,rfl⟩

lemma rank_mass {D : Set (V J)} (lim : Limit D z r k)
    {U : Space J} (hk : k ≤ R) (hu : finrank ℝ U ≤ R)
    {B : Raw J z} (sub : U ≤ span ℝ (Set.range B))
    (ker : ∀ x ∈ U, ∀ v ∈ D, form x v = 0) :
    finrank ℝ U * (r+1) ≤ k*(r+1) + R*density B := by
  by_cases h : density B ≤ r
  · exact (Nat.mul_le_mul_right _ (lim B h U sub ker).le).trans (Nat.le_add_right _ _)
  · exact (Nat.mul_le_mul hu (Nat.succ_le_of_lt (lt_of_not_ge h))).trans (Nat.le_add_left _ _)
end
end Astra.Finite
