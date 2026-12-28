import FragDelete
import FragConvolve

/-! Reduction from simultaneous query restoration to shattering after
deletion, with an explicit finite failure bound. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {q r : ℝ} {N : ℕ} {P : Law (V → B)} {T : Finset V}

def Shatter (S : (V → B) → Prop) (T U : Finset V) :=
  ∀ w : V → B, ∃ y, S y ∧ ∀ i ∈ U \ T, y i = w i

omit [DecidableEq B] in
lemma ref_mass (r : ℝ) (P : Finset V → Prop) :
    mass (refWt r : Mark V B → ℝ) (fun z => P z.1) = mass (ber r) P := by
  unfold mass
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : P U
  · simp [hu,refWt]; field_simp
  · simp [hu]

omit [Nonempty B] [Fintype B] in
lemma not_near {U E : Finset V} (he : E ⊆ U) (hd : Disjoint E T)
    {w : V → B} {S : (V → B) → Prop} {A : Mark V B → Prop}
    (h : ∀ y, S y → ¬ near T (record E w) A y) {z : Mark V B} (hz : A z) :
    ¬ Shatter S T (U ∪ z.1) := by
  intro hs
  obtain ⟨y,hy,hw⟩ := hs (fun i => if i ∈ E then w i else z.2 i)
  apply h y hy
  refine ⟨z,hz,(record_iff _ _ _).mpr ?_,?_⟩
  · intro i hi
    have hu := hw i (mem_sdiff.mpr ⟨mem_union.mpr (Or.inl (he hi)),disjoint_left.mp hd hi⟩)
    simpa [hi] using hu
  · have hh : (record E w).image Prod.fst = E := by simp [record,image_image,Function.comp_def]
    rw [hh]
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    have hiE : i ∉ E := fun h => h2 (mem_union.mpr (Or.inr h))
    have hu := hw i (mem_sdiff.mpr ⟨mem_union.mpr (Or.inr h1),
      fun h => h2 (mem_union.mpr (Or.inl h))⟩)
    simpa [hiE] using hu

omit [Nonempty B] in
lemma to_post {U : Finset V} (h : ∀ E ⊆ U, Disjoint E T → ∀ w : V → B,
    possible N r P T (record E w)) : Post N r P T U := by
  intro E he hd w
  obtain ⟨Q,hf,hw,hm⟩ := h E he hd w
  rw [card_record] at hw
  have hh : (record E w).image Prod.fst = E := by simp [record,image_image,Function.comp_def]
  rw [hh] at hm
  exact ⟨Q,fun y hy => (record_iff _ _ _).mp (hf y hy),hw,hm⟩

theorem post_delete (hq : 0 < q) (hq1 : q ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hN : 2 ≤ N) (hn : Fintype.card (V × B) ≤ N^2) (P : Law (V → B)) (T : Finset V) :
    ∃ S, 1 - 2*cut N 6 ≤ mass P.wt S ∧
      fail q (Post N r P T) ≤ 2 * fail (q*(1-r)+r) (Shatter S T) := by
  obtain ⟨A,S,hs,hnear,hh⟩ := delete_all hr hr1 hN hn P T
  refine ⟨S,hs,?_⟩
  let loss (U : Finset V) := mass (ber r) (fun C => ¬ Shatter S T (U ∪ C))
  have hl (U : Finset V) (hu : ¬Post N r P T U) : 1/2 ≤ loss U := by
    by_contra! hsmall
    apply hu
    apply to_post
    intro E he hd w
    by_contra hw
    have hbound := hh (record E w) hw
    have hd' : mass (refWt r) (A (record E w)) ≤ loss U := by
      unfold loss
      rw [← ref_mass (B := B)]
      exact mass_subset (ref_nonneg hr hr1) fun _ _ hz =>
        not_near he hd (fun y hy => hnear y hy _) hz
    exact (not_le_of_gt hbound) (hd'.trans hsmall.le)
  have he : (∑ U, ber q U * loss U) = fail (q*(1-r)+r) (Shatter S T) := by
    rw [fail_mass,mass_ind,← union_test hq]
    exact sum_congr rfl fun U _ => congrArg (ber q U * ·) (mass_ind _ _)
  have hm := markov (P := Post N r P T) (loss := loss) hq.le hq1
    (fun U => mass_nn (ber_nn hr hr1) _) hl
  linarith

end Frag
