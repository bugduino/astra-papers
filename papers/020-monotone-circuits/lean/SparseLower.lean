import SparseBlock
import SparseCoupling

/-! Exact obstructions for all couplings of the lower-example law, including
the entropy bound by a direct finite log-sum inequality. -/
noncomputable section
namespace Sparse
open Finset Real
variable {V Ω : Type*} [Fintype V] [DecidableEq V] {p q z : ℝ} {w : ℕ}

omit [Fintype V] in
theorem blocks_exists (hw : 0 < w) (S : Finset V) (m : ℕ) (hm : m*w ≤ S.card) :
    ∃ M : Finset (Finset V), Blocks w M ∧ M.card = m ∧ ∀ E ∈ M, E ⊆ S := by
  induction m generalizing S with
  | zero => exact ⟨∅,by simp [Blocks]⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hm
    obtain ⟨E,he,hc⟩ := exists_subset_card_eq (show w ≤ S.card by omega)
    have hh : m*w ≤ (S \ E).card := by rw [card_sdiff he,hc]; omega
    obtain ⟨M,hM,hsize,hsub⟩ := ih _ hh
    have hd (F) (hf : F ∈ M) : Disjoint E F := disjoint_sdiff.mono_right (hsub F hf)
    have hn : E ∉ M := fun h =>
      (card_pos.mp (hc.symm ▸ hw : 0 < E.card)).ne_empty (disjoint_self.mp (hd E h))
    refine ⟨insert E M, ⟨?_,?_⟩,by rw [card_insert_of_not_mem hn,hsize],?_⟩
    · intro F hf
      rcases mem_insert.mp hf with rfl | hf
      · exact hc
      · exact hM.1 _ hf
    · intro F hf G hg hne
      rcases mem_insert.mp hf with rfl | hfi <;> rcases mem_insert.mp hg with rfl | hg
      · contradiction
      · exact hd _ hg
      · exact (hd _ hfi).symm
      · exact hM.2 _ hfi _ hg hne
    · intro F hf
      rcases mem_insert.mp hf with rfl | hf
      · exact he
      · exact (hsub F hf).trans sdiff_subset

theorem geo_id (p : ℝ) (w : ℕ) : (1-p)*geo p w = p*(1-p^w) := by
  induction w with
  | zero => simp [geo]
  | succ w ih =>
    rw [geo_succ,pow_succ]
    linarith [congrArg (fun t => p*t) ih]

theorem root_exists (hz : 1/2 < z) (h1 : z < 1) (hw : 1 ≤ geo z w) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ p ≤ z ∧ 1-p = p*(1-p^w) := by
  have hh : geo (1/2) w < 1 := by
    have hh' := geo_id (1/2) w
    have hp : (0:ℝ) < (1/2)^w := by positivity
    linarith
  have hc : Continuous (fun x : ℝ => geo x w) := by
    unfold geo
    exact continuous_finset_sum _ (fun j _ => continuous_id.pow _)
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc hz.le hc.continuousOn ⟨hh.le,hw⟩
  refine ⟨p,by linarith [hp.1],hp.2.trans_lt h1,hp.2,?_⟩
  simpa only [he,mul_one] using geo_id p w

theorem lower_example (V : Type*) [Fintype V] [DecidableEq V]
    (hz : 1/2 < z) (h1 : z < 1) (hw : 0 < w) (hgeo : 1 ≤ geo z w) :
    ∃ (Y : Law (Finset V)) (M : Finset (Finset V)),
      LocalCap Y id z ∧ Blocks w M ∧ M.card = Fintype.card V / w ∧
        Y.prob (avoid id M) = 1 := by
  obtain ⟨p,hp,hp1,hpz,hr⟩ := root_exists hz h1 hgeo
  obtain ⟨M,hM,hsize,_⟩ := blocks_exists hw (univ : Finset V) (Fintype.card V / w)
    (by simpa using Nat.div_mul_le_self (Fintype.card V) w)
  obtain ⟨Y,hY,ha⟩ := block_source hp hp1 hw hr M hM hpz
  exact ⟨Y,M,hY,hM,hsize,ha⟩

theorem Law.prob_le_one {α : Type*} (P : Law α) (A : α → Prop) : P.prob A ≤ 1 := by
  unfold Law.prob
  refine le_trans (P.mono (g:=fun _ => 1) ?_) (P.const 1).le
  intro i; split <;> norm_num

theorem Law.prob_mass {α : Type*} [Fintype α] (P : Law α) (A : α → Prop)
    [DecidablePred A] : P.prob A = ∑ i, if A i then P.mass i else 0 := by
  classical
  conv_lhs => unfold Law.prob; rw [P.expand]
  exact sum_congr rfl fun i _ => by by_cases h : A i <;> simp [h]

theorem kl_event {α : Type*} [Fintype α] (P : Law α) (b : α → ℝ)
    (hb : ∀ i, 0 < b i) (A : α → Prop) [DecidablePred A]
    (ha : P.prob A = 1) {r : ℝ} (hr : 0 < r)
    (hbr : (∑ i, if A i then b i else 0) = r) :
    -log r ≤ kl P.mass b := by
  have hz (i) (hi : ¬ A i) : P.mass i = 0 := by
    have he : (∑ j, if A j then 0 else P.mass j) = 0 := by
      have hsum : ∑ j, (if A j then 0 else P.mass j) = (∑ j, P.mass j) - P.prob A := by
        rw [P.prob_mass,← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by split <;> simp
      rw [hsum,P.mass_sum,ha,sub_self]
    have hn (j) (_ : j ∈ univ) : 0 ≤ if A j then 0 else P.mass j := by
      split <;> simp [P.mass_nn]
    simpa [hi] using (sum_eq_zero_iff_of_nonneg hn).mp he i (mem_univ i)
  calc
    _ = ∑ i, (P.mass i * (1 - log r) - (if A i then b i else 0) / r) := by
      simp only [div_eq_mul_inv]
      rw [sum_sub_distrib,← sum_mul,← sum_mul,P.mass_sum,hbr,mul_inv_cancel₀ hr.ne']
      ring
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : A i
      · rw [if_pos hi]
        rcases (P.mass_nn i).eq_or_lt with he | hp
        · rw [← he,zero_mul,zero_mul]
          exact sub_le_self _ (div_nonneg (hb i).le hr.le)
        have hh := log_le_sub_one_of_pos (div_pos (div_pos (hb i) hr) hp)
        rw [log_div (div_pos (hb i) hr).ne' hp.ne',log_div (hb i).ne' hr.ne'] at hh
        have h := mul_le_mul_of_nonneg_right hh hp.le
        rw [sub_mul (_ / P.mass i),div_mul_cancel₀ _ hp.ne'] at h
        rw [log_div hp.ne' (hb i).ne']
        linarith
      · simp [hi,hz i hi]

omit [Fintype V] in
theorem lost_lower (P : Law Ω) (Y Z : Ω → Finset V)
    (M : Finset (Finset V)) (h : P.prob (avoid Y M) = 1) :
    1 - (P.map Z).prob (avoid id M) ≤ P.E (fun i => lost (Y i) (Z i)) := by
  classical
  rw [← h,sub_le_iff_le_add]
  change P.prob (avoid Y M) ≤ P.E (fun i => lost (Y i) (Z i)) +
    P.E (fun i => if avoid id M (Z i) then 1 else 0)
  unfold Law.prob
  rw [← P.add]
  apply P.mono
  intro i
  by_cases ha : avoid Y M i
  · by_cases hs : Z i ⊆ Y i
    · have h' : avoid id M (Z i) := fun E hE hsub => ha E hE (hsub.trans hs)
      simp [lost,hs,ha,h']
    · simp [lost,hs,ha]
      split <;> norm_num
  · simp [ha,lost]
    split <;> split <;> norm_num

theorem lower_error (hq : 0 < q) (h1 : q < 1) (P : Law Ω) (Y Z : Ω → Finset V)
    (M : Finset (Finset V)) (hm : Blocks w M) (h : P.prob (avoid Y M) = 1)
    (hZ : ∀ t, (P.map Z).mass t = Frag.ber q t) :
    1 - (1-q^w)^M.card ≤ P.E (fun i => lost (Y i) (Z i)) := by
  classical
  have hh := lost_lower P Y Z M h
  have ha := product_avoid hq h1 M hm
  rw [product_prob] at ha
  simpa only [Law.prob_mass,hZ,ha] using hh

theorem lower_entropy (hq : 0 < q) (h1 : q < 1) (hw : 0 < w)
    (P : Law Ω) (Y J : Ω → Finset V) (M : Finset (Finset V)) (hm : Blocks w M)
    (h : P.prob (avoid Y M) = 1) (hs : P.E (fun i => lost (Y i) (J i)) = 0) :
    -((M.card : ℝ) * log (1-q^w)) ≤ kl (P.map J).mass (Frag.ber q) := by
  classical
  have hh := lost_lower P Y J M h
  have ha : (P.map J).prob (avoid id M) = 1 :=
    le_antisymm (Law.prob_le_one _ _) (by linarith)
  have he := product_avoid hq h1 M hm
  rw [product_prob] at he
  rw [← log_pow]
  exact kl_event _ _ (fun _ => mul_pos (pow_pos hq _) (pow_pos (sub_pos.mpr h1) _))
    (avoid id M) ha (pow_pos (sub_pos.mpr (pow_lt_one₀ hq.le h1 hw.ne')) _) he

end Sparse
