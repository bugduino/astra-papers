import FragAgreements

/-! Mask-matching: exact reference avoidance probability and the
corresponding bound for the reweighted law. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {q r C : ℝ} {P Q : Law (V → B)} {T : Finset V}
  {u k : ℕ} {M : Finset (Finset V)}

def NoSet (M : Finset (Finset V)) (U : Finset V) := ∀ E ∈ M, ¬ E ⊆ U

omit [Fintype V] in
lemma noSet_union {E : Finset V} (hd : ∀ F ∈ M, Disjoint F E) (U : Finset V) :
    NoSet M (U ∪ E) ↔ NoSet M U := by
  constructor
  · exact fun h F hf hs => h F hf (hs.trans subset_union_left)
  · intro h F hf hs
    exact h F hf (fun v hv => (mem_union.mp (hs hv)).resolve_right
      (disjoint_left.mp (hd F hf) hv))

lemma noSet_prob (hq : 0 < q) (hd : (↑M : Set (Finset V)).PairwiseDisjoint id) :
    mass (ber q) (NoSet M) = ∏ E ∈ M, (1 - q^E.card) := by
  induction M using Finset.induction_on with
  | empty => simp [NoSet,mass,ber_sum]
  | @insert E M he ih =>
    have hdis : ∀ F ∈ M, Disjoint F E := fun F hf =>
      hd (mem_insert_of_mem hf) (mem_insert_self _ _) (by intro h; exact he (h ▸ hf))
    have hd' : (↑M : Set (Finset V)).PairwiseDisjoint id := fun _ h _ h' hne =>
      hd (mem_insert_of_mem h) (mem_insert_of_mem h') hne
    rw [prod_insert he,← ih hd',sub_mul,one_mul,mass_ind,mass_ind]
    have hf := force hq E (ind (NoSet M))
    have hi (U : Finset V) : ind (NoSet M) (U ∪ E) = ind (NoSet M) U := by
      simp only [ind,noSet_union hdis]
    simp_rw [hi] at hf
    rw [← hf,← sum_sub_distrib]
    refine sum_congr rfl fun U _ => ?_
    have hh : NoSet (insert E M) U ↔ ¬ E ⊆ U ∧ NoSet M U := by simp [NoSet]
    by_cases h : E ⊆ U <;> by_cases h' : NoSet M U <;> simp [ind,hh,h,h']

lemma rate_le_one (hr1 : r ≤ 1) (B : Type) [Fintype B] [Nonempty B] :
    r / Fintype.card B ≤ 1 :=
  (div_le_one (by positivity)).mpr (hr1.trans (by exact_mod_cast Fintype.card_pos))

theorem mask_matching (h : Mask r P T) (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ C)
    (hd : ∀ y, Q.wt y ≤ C * P.wt y) (hm : MatchingOff u T M) (w : V → B) :
    mass Q.wt (Avoids M w) ≤ (2*C) * (1-(r/Fintype.card B)^u)^M.card := by
  obtain ⟨K,hn,hK,hcap,hs⟩ := h.agreement hr hc hd w
  have hp : 0 < r/Fintype.card B := by positivity
  have hp1 := rate_le_one hr1 B
  calc
    _ = ∑ W, mass (K W) (Avoids M w) := by
      unfold mass
      rw [sum_comm]
      exact sum_congr rfl fun y _ => by by_cases h : Avoids M w y <;> simp [h,hK]
    _ ≤ (2*C) * mass (ber (r/Fintype.card B)) (NoSet M) := by
      unfold mass
      rw [mul_sum]
      refine sum_le_sum fun W _ => ?_
      by_cases hw : NoSet M W
      · rw [if_pos hw]
        exact (mass_le (hn W) _).trans (hcap W)
      rw [if_neg hw,mul_zero]
      apply sum_nonpos
      intro y _
      split
      · rename_i hy
        by_contra! hpos
        apply hw
        intro E he hew
        exact hy E he (fun i hi => hs W y hpos i
          (mem_sdiff.mpr ⟨hew hi,disjoint_left.mp (hm.off _ he) hi⟩))
      · exact le_rfl
    _ ≤ _ := by
      rw [noSet_prob hp hm.disj,← prod_const]
      refine mul_le_mul_of_nonneg_left (prod_le_prod ?_ ?_) (by positivity)
      · exact fun E _ => sub_nonneg.mpr (pow_le_one₀ hp.le hp1)
      · exact fun E he => sub_le_sub_left (pow_le_pow_of_le_one hp.le hp1 (hm.size _ he)) _

end Frag
