import FragShatter
import SparseExponential
import SparseSample

/-! Reduction from weak avoidance in the query argument to the ordinary
sparse-source coupling theorem. A small atom at the full set pays for
the missing estimates below the matching-size threshold. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {q d a ε : ℝ} {S : (V → B) → Prop} {T : Finset V}
  {P : Law (V → B)} {u k : ℕ}

def agreement (T : Finset V) (w y : V → B) :=
  univ.filter (fun i => i ∈ T ∨ y i = w i)

def src (P : Law (V → B)) (T : Finset V) (w : V → B) :=
  (Sparse.Law.ofMass P.wt P.nn P.total).map (agreement T w)

omit [Nonempty B] in
lemma src_event (P : Law (V → B)) (T : Finset V) (w : V → B) (D : Finset V → Prop) :
    (src P T w).prob D = mass P.wt (fun y => D (agreement T w y)) := by
  unfold src Sparse.Law.map Sparse.Law.bind Sparse.Law.point Sparse.Law.ofMass Sparse.Law.prob
  dsimp only
  exact sum_congr rfl fun y _ => by by_cases h : D (agreement T w y) <;> simp [h]

omit [Nonempty B] in
lemma weak_avoid (h : Weak u k a P T) (ha : 0 ≤ a) (w : V → B)
    (M : Finset (Finset V)) (hm : Sparse.Matching u M) (hk : k ≤ M.card) :
    (src P T w).prob (Sparse.avoid id M) ≤ a^M.card := by
  rw [src_event]
  by_cases he : ∃ E ∈ M, E ⊆ T
  · obtain ⟨E,he,hT⟩ := he
    have hh (y : V → B) : ¬ Sparse.avoid id M (agreement T w y) :=
      fun h => h E he (fun i hi => mem_filter.mpr ⟨mem_univ _,Or.inl (hT hi)⟩)
    simp [mass,hh]
    positivity
  push_neg at he
  let f (E : Finset V) := E \ T
  have hn (E : Finset V) (hE : E ∈ M) : (f E).Nonempty :=
    sdiff_nonempty.mpr (he E hE)
  have hc : (M.image f).card = M.card := by
    refine card_image_iff.mpr fun E hE F hF heq => ?_
    obtain ⟨v,hv⟩ := hn E hE
    have hv' : v ∈ f F := heq ▸ hv
    by_contra hne
    exact disjoint_left.mp (hm.2 E hE F hF hne) (mem_sdiff.mp hv).1 (mem_sdiff.mp hv').1
  have hmatch : MatchingOff u T (M.image f) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro E hE
      obtain ⟨E,he1,rfl⟩ := mem_image.mp hE
      exact hn E he1
    · intro E hE
      obtain ⟨E,he1,rfl⟩ := mem_image.mp hE
      exact (card_le_card sdiff_subset).trans (hm.1 E he1).2
    · intro E hE
      obtain ⟨E,_,rfl⟩ := mem_image.mp hE
      exact disjoint_left.mpr fun v hv => (mem_sdiff.mp hv).2
    · intro E hE F hF hne
      obtain ⟨E,he1,rfl⟩ := mem_image.mp hE
      obtain ⟨F,hf1,rfl⟩ := mem_image.mp hF
      exact (hm.2 E he1 F hf1 (fun h => hne (congrArg f h))).mono sdiff_subset sdiff_subset
  have hh := h _ hmatch (hc.symm ▸ hk) w
  rw [hc] at hh
  refine le_trans (mass_subset P.nn ?_) hh
  intro y _ hy E hE hyes
  obtain ⟨E,he1,rfl⟩ := mem_image.mp hE
  apply hy E he1
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact or_iff_not_imp_left.mpr fun hn => hyes _ (mem_sdiff.mpr ⟨hi,hn⟩)

def padded (μ : Sparse.Law (Finset V)) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) :=
  Sparse.Law.mix (d^k) (pow_nonneg hd _) (pow_le_one₀ hd hd1) (Sparse.Law.point univ) μ

omit [Nonempty B] in
theorem padded_avoids (h : Weak u k a P T) (ha : 0 ≤ a) (had : a ≤ d) (hd1 : d ≤ 1)
    (w : V → B) : Sparse.Avoids (padded (src P T w) k (ha.trans had) hd1) d u := by
  have hd := ha.trans had
  intro M hm
  by_cases he : M = ∅
  · subst M
    have h' (x : Finset V) : Sparse.avoid id ∅ x := by simp [Sparse.avoid]
    simp [Sparse.Law.prob,h',Sparse.Law.const]
  have hbad : ¬Sparse.avoid id M (univ : Finset V) := by
    obtain ⟨E,hE⟩ := nonempty_iff_ne_empty.mpr he
    exact fun h => h E hE (subset_univ _)
  have heq : (padded (src P T w) k hd hd1).prob (Sparse.avoid id M) =
      d^k * (src P T w).prob (Sparse.avoid id M) := by
    simp [padded,Sparse.Law.mix,Sparse.Law.point,Sparse.Law.prob,hbad]
  rw [heq]
  by_cases hk : k ≤ M.card
  · refine (mul_le_mul_of_nonneg_left (weak_avoid h ha w M hm hk) (pow_nonneg hd _)).trans ?_
    exact (mul_le_of_le_one_left (pow_nonneg ha _) (pow_le_one₀ hd hd1)).trans
      (pow_le_pow_left₀ ha had _)
  · refine (mul_le_of_le_one_right (pow_nonneg hd _) ?_).trans
      (pow_le_pow_of_le_one hd hd1 (le_of_not_ge hk))
    rw [src_event]
    exact (mass_le P.nn _).trans P.total.le


omit [Nonempty B] in
/-- The extra atom for small matchings costs only 1-d^k in the coupling
error. No choices on dummy coordinates outside the active set are needed. -/
theorem follows_of_sparse (h : Weak u k a P T) (ha : 0 ≤ a) (had : a ≤ d) (hd1 : d ≤ 1)
    (hs : ∀ y, 0 < P.wt y → S y)
    (hc : ∀ μ : Sparse.Law (Finset V), Sparse.Avoids μ d u →
      Nonempty (Sparse.Coupling μ q ε)) :
    Follows S T q (ε + (1-d^k)) := by
  intro w
  let μ := padded (src P T w) k (ha.trans had) hd1
  obtain ⟨c⟩ := hc μ (padded_avoids h ha had hd1 w)
  let Bad (W : Finset V) := ¬ Realizable S T w W
  have hb : (src P T w).prob Bad = 0 := by
    rw [src_event]
    refine sum_eq_zero fun y _ => ?_
    split
    · rename_i hbad
      rcases (P.nn y).eq_or_lt with he|hy
      · exact he.symm
      exfalso
      refine hbad ⟨y,hs y hy,?_⟩
      intro i hi
      obtain ⟨hi,ht⟩ := mem_sdiff.mp hi
      exact (mem_filter.mp hi).2.resolve_left ht
    · rfl
  have he : μ.prob Bad ≤ 1-d^k := by
    have hu := sub_nonneg.mpr (pow_le_one₀ (ha.trans had) hd1 (n := k))
    change (1-d^k)*(Sparse.Law.point univ).prob Bad + d^k*(src P T w).prob Bad ≤ _
    rw [hb,mul_zero,add_zero]
    exact mul_le_of_le_one_right hu (by
      unfold Sparse.Law.prob Sparse.Law.point; dsimp; split <;> norm_num)
  have he' : (∑ W, (if Bad W then μ.mass W else 0)) ≤ 1-d^k := by
    refine le_trans (le_of_eq ?_) he
    unfold Sparse.Law.prob
    rw [μ.expand]
    exact sum_congr rfl fun W _ => by by_cases h : Bad W <;> simp [h]
  rw [fail_mass]
  have hx : mass (ber q) Bad = ∑ W, ∑ U, if Bad U then c.m W U else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun U _ => by
      by_cases h : Bad U
      · simpa [h,Sparse.col] using (c.product U).symm
      · simp [h]
  rw [hx]
  refine le_trans ?_ (add_le_add c.error he')
  rw [← sum_add_distrib]
  refine sum_le_sum fun W _ => ?_
  rw [← c.row]
  by_cases hw : Bad W
  · rw [if_pos hw]
    refine le_trans (sum_le_sum (g := fun U => c.m W U) fun U _ => by
      split <;> simp [c.nn]) (le_add_of_nonneg_left (sum_nonneg fun U _ => ?_))
    unfold Sparse.lost
    split <;> simp [c.nn]
  · rw [if_neg hw,add_zero]
    refine sum_le_sum fun U _ => ?_
    by_cases hus : U ⊆ W
    · have hnu : ¬Bad U := by
        obtain ⟨y,hy,hw⟩ := not_not.mp hw
        exact fun h => h ⟨y,hy,fun i hi => hw i (mem_sdiff.mpr
          ⟨hus (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)⟩
      simp [hnu,Sparse.lost,hus]
    · simp [Sparse.lost,hus]
      split <;> simp [c.nn]

end Frag
