import SparseAvoid
import FragBasic

/-! The disjoint-block lower example. We condition the entire product law
to miss every full block. Leftover bits can retain the original rate. -/
noncomputable section
namespace Sparse
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ} {w : ℕ}

def product (V : Type*) [Fintype V] [DecidableEq V] (hp : 0 < p) (h1 : p < 1) :=
  Law.ofMass (Frag.ber p : Finset V → ℝ) (Frag.ber_nn hp.le h1.le) (Frag.ber_sum p V)

theorem product_prob (hp : 0 < p) (h1 : p < 1) (A : Finset V → Prop) [DecidablePred A] :
    (product V hp h1).prob A = ∑ z, if A z then Frag.ber p z else 0 := by
  classical
  unfold product Law.prob Law.ofMass
  refine sum_congr rfl fun z _ => ?_
  by_cases h : A z <;> simp [h]

theorem miss_equal (hp : 0 < p) (h1 : p < 1) (x : Finset V)
    (A B : Finset V → Prop)
    (hi : ∀ s, A (s ∪ x) ↔ A s)
    (hb : ∀ s, B s ↔ A s ∧ ¬x ⊆ s) :
    (product V hp h1).prob B = (1-p^x.card) * (product V hp h1).prob A := by
  classical
  have hh := Frag.plant hp x (fun s => if A s then 1 else 0)
  simp_rw [hi] at hh
  have hk : (∑ s, if A s ∧ x ⊆ s then Frag.ber p s else 0)
        = p^x.card * (product V hp h1).prob A := by
    conv_rhs =>
      simp only [Law.prob, product, Law.ofMass]
      rw [hh]
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : A s <;> by_cases ht : x ⊆ s <;> simp [h,ht,Frag.like]
    field_simp
  rw [sub_mul,one_mul,← hk,product_prob,product_prob,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : A s <;> by_cases ht : x ⊆ s <;> simp [hb,h,ht]

theorem product_cyl (hp : 0 < p) (h1 : p < 1) (X Z : Finset V) (hd : Disjoint X Z) :
    (product V hp h1).prob (cylinder id X Z) = p ^ X.card * (1-p)^Z.card := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    rw [product_prob]
    simpa [cylinder] using Frag.contains hp X
  | @insert v Z hv ih =>
    rw [disjoint_insert_right] at hd
    rw [miss_equal hp h1 {v} (cylinder id X Z) _ ?_ ?_, ih hd.2,card_singleton,pow_one,
      card_insert_of_not_mem hv,pow_succ]
    · ring
    · intro s
      have hh : X ⊆ s ∪ {v} ↔ X ⊆ s := by
        refine ⟨fun h i hi => (mem_union.mp (h hi)).resolve_right ?_,fun h => h.trans subset_union_left⟩
        intro he
        exact hd.1 ((mem_singleton.mp he) ▸ hi)
      simp [cylinder,hh,disjoint_union_right,hv]
    · intro s; simp [cylinder,disjoint_insert_left]; tauto

def Blocks (w : ℕ) (M : Finset (Finset V)) : Prop :=
  (∀ E ∈ M, E.card = w) ∧
  ∀ E ∈ M, ∀ F ∈ M, E ≠ F → Disjoint E F

omit [Fintype V] [DecidableEq V] in
theorem Blocks.sub {M M' : Finset (Finset V)} (hm : Blocks w M) (h : M' ⊆ M) :
    Blocks w M' := ⟨fun E he => hm.1 E (h he),fun E he F hf => hm.2 E (h he) F (h hf)⟩

def event (M : Finset (Finset V)) (X Z : Finset V) (s : Finset V) :=
  cylinder id X Z s ∧ avoid id M s

theorem block_step (hp : 0 < p) (h1 : p < 1) (E : Finset V) (M : Finset (Finset V))
    (he : ∀ F ∈ M, Disjoint F E) (X Z : Finset V) :
    (product V hp h1).prob (event (insert E M) X Z) =
      (if Disjoint E Z then 1 - p^(E \ X).card else 1) *
        (product V hp h1).prob (event M X Z) := by
  by_cases h : Disjoint E Z
  · rw [if_pos h]
    apply miss_equal
    · intro s
      have hc (F : Finset V) (hf : Disjoint F (E \ X)) :
          F ⊆ s ∪ E \ X ↔ F ⊆ s := by
        exact ⟨fun hs i hi => (mem_union.mp (hs hi)).resolve_right
          (disjoint_left.mp hf hi), fun hs => hs.trans subset_union_left⟩
      have ha : avoid id M (s ∪ E \ X) ↔ avoid id M s := by
        exact ⟨fun ha F hf hs => ha F hf (hs.trans subset_union_left),
          fun ha F hf hs => ha F hf ((hc F ((he F hf).mono_right sdiff_subset)).mp hs)⟩
      have hh := hc X disjoint_sdiff
      have hz := h.symm.mono_right (show E \ X ⊆ E from sdiff_subset)
      simp only [event,ha,cylinder,id_eq,hh,disjoint_union_right,hz,and_true]
    · intro s
      simp only [event,cylinder,id_eq,avoid,mem_insert,or_imp,forall_and,forall_eq]
      constructor
      · rintro ⟨hc,he',hm⟩
        refine ⟨⟨hc,hm⟩,fun hsub => he' ?_⟩
        intro i hi
        by_cases hx : i ∈ X
        · exact hc.1 hx
        · exact hsub (mem_sdiff.mpr ⟨hi,hx⟩)
      · rintro ⟨⟨hc,hm⟩,he'⟩
        exact ⟨hc,fun hs => he' (sdiff_subset.trans hs),hm⟩
  · rw [if_neg h,one_mul]
    have heq : event (insert E M) X Z = event M X Z := by
      funext s
      apply propext
      simp only [event,cylinder,id_eq,avoid,mem_insert,or_imp,forall_and,forall_eq]
      exact ⟨fun hs => ⟨hs.1,hs.2.2⟩,
        fun hs => ⟨hs.1,fun hs' => h (hs.1.2.symm.mono_left hs'),hs.2⟩⟩
    rw [heq]

theorem product_avoid (hp : 0 < p) (h1 : p < 1) (M : Finset (Finset V))
    (hm : Blocks w M) :
    (product V hp h1).prob (avoid id M) = (1 - p^w)^M.card := by
  classical
  induction M using Finset.induction_on with
  | empty => simp [avoid,Law.prob,Law.const]
  | @insert E M he ih =>
    have h := block_step hp h1 E M (fun F hf =>
      hm.2 F (mem_insert_of_mem hf) E (mem_insert_self _ _) (by rintro rfl; contradiction)) ∅ ∅
    have hh := ih (hm.sub (subset_insert _ _))
    have eq (N : Finset (Finset V)) : event N ∅ ∅ = avoid id N := by funext s; simp [event,cylinder]
    simpa [eq,hm.1 E (mem_insert_self _ _),hh,card_insert_of_not_mem he,pow_succ']
      using h

theorem block_cyl (hp : 0 < p) (h1 : p < 1) (M : Finset (Finset V))
    (hm : Blocks w M) (X Z : Finset V) (hd : Disjoint X Z) :
    (product V hp h1).prob (event M X Z) ≤
      p^X.card * (1-p)^Z.card * (1-p^w)^(M.filter (fun E => Disjoint E Z)).card := by
  classical
  induction M using Finset.induction_on with
  | empty =>
    have he : event ∅ X Z = cylinder id X Z := by funext s; simp [event,avoid]
    simp [he,product_cyl hp h1 X Z hd]
  | @insert E M he ih =>
    have h := block_step hp h1 E M (fun F hf =>
      hm.2 F (mem_insert_of_mem hf) E (mem_insert_self _ _) (by rintro rfl; contradiction)) X Z
    rw [h,filter_insert]
    specialize ih (hm.sub (subset_insert _ _))
    by_cases hdz : Disjoint E Z
    · have hsize : (E \ X).card ≤ w := (card_le_card sdiff_subset).trans
        (hm.1 E (mem_insert_self _ _)).le
      have hh := pow_le_pow_of_le_one hp.le h1.le hsize
      have hn := sub_nonneg.mpr (pow_le_one₀ hp.le h1.le (n := (E \ X).card))
      have hne : E ∉ M.filter (fun E => Disjoint E Z) :=
        fun h => he (mem_filter.mp h).1
      rw [if_pos hdz,if_pos hdz,card_insert_of_not_mem hne,pow_succ,← mul_assoc,mul_comm _ (1-p^w)]
      apply (mul_le_mul_of_nonneg_left ih hn).trans
      apply mul_le_mul_of_nonneg_right (sub_le_sub_left hh 1)
      exact mul_nonneg (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr h1.le) _))
        (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.le h1.le)) _)
    · simpa only [if_neg hdz,one_mul] using ih

omit [Fintype V] in
theorem blocks_hit (M : Finset (Finset V)) (hm : Blocks w M) (Z : Finset V) :
    M.card ≤ Z.card + (M.filter (fun E => Disjoint E Z)).card := by
  classical
  let T := M.filter (fun E => ¬ Disjoint E Z)
  have he : T.card ≤ Z.card := calc
    _ = ∑ _ ∈ T, (1:ℕ) := by simp
    _ ≤ ∑ E ∈ T, (E ∩ Z).card := by
      refine sum_le_sum fun E h => ?_
      obtain ⟨i,hi,hz⟩ := not_disjoint_iff.mp (mem_filter.mp h).2
      exact card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hz⟩⟩
    _ = (T.biUnion (fun E => E ∩ Z)).card := by
      symm
      apply card_biUnion
      intro E hE F hF hne
      exact (hm.2 E (mem_filter.mp hE).1 F (mem_filter.mp hF).1 hne).mono
        inter_subset_left inter_subset_left
    _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have h := filter_card_add_filter_neg_card_eq_card (s:=M) (fun E => Disjoint E Z)
  unfold T at he
  omega

theorem block_bound (hp : 0 < p) (h1 : p < 1) (hroot : 1-p = p*(1-p^w))
    (M : Finset (Finset V)) (hm : Blocks w M) (X Z : Finset V) (hd : Disjoint X Z) :
    (product V hp h1).prob (event M X Z) ≤
      p^(X.card + Z.card) * (1-p^w)^M.card := by
  refine (block_cyl hp h1 M hm X Z hd).trans ?_
  rw [hroot,mul_pow,← mul_assoc,mul_assoc _ ((1-p^w)^Z.card),← pow_add,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (sub_nonneg.mpr (pow_le_one₀ hp.le h1.le)) (sub_le_self _ (pow_nonneg hp.le _))
    (blocks_hit M hm Z)) (pow_nonneg hp.le _)

theorem Law.condition {α : Type*} (P : Law α) (A : α → Prop) (h : 0 < P.prob A) :
    ∃ Q : Law α, ∀ B, Q.prob B = P.prob (fun i => B i ∧ A i) / P.prob A := by
  classical
  let Q : Law α :=
    { E := fun f => P.E (fun i => if A i then f i else 0) / P.prob A
      const := by
        intro a
        apply (div_eq_iff h.ne').mpr
        unfold prob
        rw [← P.mul]
        exact P.congr fun i => by simp [mul_ite]
      add := by
        intro f g
        rw [← add_div,← P.add]
        exact congrArg (· / P.prob A) (P.congr fun i => by split <;> simp)
      mul := by
        intro a f
        rw [← mul_div_assoc,← P.mul]
        exact congrArg (· / P.prob A) (P.congr fun i => by simp [mul_ite])
      mono := by
        intro f g hfg
        exact div_le_div_of_nonneg_right (P.mono fun i => by split <;> simp [hfg]) h.le }
  refine ⟨Q,fun B => ?_⟩
  apply congrArg (· / P.prob A)
  exact P.congr fun i => by by_cases ha : A i <;> simp [ha]

/-- At the root rate, the conditional source satisfies every cylinder bound. -/
theorem block_source (hp : 0 < p) (h1 : p < 1) (hw : 0 < w)
    (hroot : 1-p = p*(1-p^w)) (M : Finset (Finset V)) (hm : Blocks w M)
    {z : ℝ} (hz : p ≤ z) :
    ∃ Y : Law (Finset V), LocalCap Y id z ∧ Y.prob (avoid id M) = 1 := by
  have ha := product_avoid hp h1 M hm
  have hpos : 0 < (product V hp h1).prob (avoid id M) := by
    rw [ha]
    exact pow_pos (sub_pos.mpr (pow_lt_one₀ hp.le h1 hw.ne')) _
  obtain ⟨Y,hY⟩ := Law.condition _ _ hpos
  refine ⟨Y,fun X Z hd => ?_,?_⟩
  · rw [hY]
    apply (div_le_iff₀ hpos).mpr
    rw [ha]
    exact (block_bound hp h1 hroot M hm X Z hd).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hz _)
        (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hp.le h1.le)) _))
  · rw [hY]
    simp only [and_self,div_self hpos.ne']

end Sparse
