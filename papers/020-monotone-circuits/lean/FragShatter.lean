import FragAlign
import FragMatching
import FragAvoid

/-! A bound on the coupling failure for every fixed coloring implies
shattering of product masks and shattering under spread laws. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {q R ε : ℝ} {S : (V → B) → Prop} {T : Finset V}

def Realizable (S : (V → B) → Prop) (T : Finset V) (w : V → B) (U : Finset V) :=
  ∃ y, S y ∧ ∀ i ∈ U \ T, y i = w i

def Follows (S : (V → B) → Prop) (T : Finset V) (q ε : ℝ) :=
  ∀ w, fail q (Realizable S T w) ≤ ε

theorem bad_subset (h : Follows S T q ε) (hq : 0 < q) (h1 : q ≤ 1) :
    mass (ber (q / Fintype.card B)) (fun U : Finset V => ∃ E ⊆ U, ¬Shatter S T E) ≤ ε := by
  let D (U E : Finset V) := E ⊆ U ∧ ¬ Shatter S T E
  let w : V → B := fun _ => Classical.arbitrary B
  have hw (E : Finset V) : ∃ v, ¬ Shatter S T E → ¬ Realizable S T v E := by
    by_cases hs : Shatter S T E
    · exact ⟨w,fun h => (h hs).elim⟩
    unfold Shatter at hs
    obtain ⟨v,hv⟩ := not_forall.mp hs
    exact ⟨v,fun _ => hv⟩
  choose σ hσ using hw
  let P := Law.uniform (V → B)
  have he (v : V → B) : mass (ber q) (fun U => Realizes (D U) σ v) ≤ ε := by
    have hh := h v
    rw [fail_mass] at hh
    refine le_trans (mass_subset (ber_nn hq.le h1) ?_) hh
    rintro U _ ⟨E,⟨he,hbad⟩,hm⟩ ⟨y,hy,hv⟩
    apply hσ E hbad
    refine ⟨y,hy,?_⟩
    intro i hi
    obtain ⟨hi,hT⟩ := mem_sdiff.mp hi
    exact (hv i (mem_sdiff.mpr ⟨he hi,hT⟩)).trans (hm i hi)
  rw [← reference_agrees hq w,push_event]
  calc
    _ = ∑ U, ber q U * mass P.wt (Realizes (D U) (fun _ => w)) := by
      unfold mass
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun U _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have heq : (∃ E ⊆ agreeSet w (U,v), ¬ Shatter S T E) ↔
          Realizes (D U) (fun _ => w) v := by
        constructor
        · rintro ⟨E,he,hb⟩
          exact ⟨E,⟨fun i hi => (mem_filter.mp (he hi)).1,hb⟩,fun i hi => (mem_filter.mp (he hi)).2⟩
        · rintro ⟨E,⟨he,hb⟩,hv⟩
          exact ⟨E, fun i hi => mem_filter.mpr ⟨he hi,hv i hi⟩,hb⟩
      by_cases hh : Realizes (D U) (fun _ => w) v <;> simp [heq,hh,refWt,P,Law.uniform]
    _ ≤ ∑ U, ber q U * mass P.wt (Realizes (D U) σ) := sum_le_sum fun U _ =>
      mul_le_mul_of_nonneg_left (align_all _ _ _) (ber_nn hq.le h1 _)
    _ = ∑ v, P.wt v * mass (ber q) (fun U => Realizes (D U) σ v) :=
      (exchange_event q P.wt (fun v U => Realizes (D U) σ v)).symm
    _ ≤ _ := by
      refine le_trans (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (he v) (P.nn _)) ?_
      rw [← sum_mul,P.total,one_mul]

theorem shatter_mask (h : Follows S T q ε) (hq : 0 < q) (h1 : q ≤ 1) :
    fail (q / Fintype.card B) (Shatter S T) ≤ ε := by
  rw [fail_mass]
  refine le_trans (mass_subset (ber_nn (by positivity) (rate_le_one h1 B)) ?_)
    (bad_subset h hq h1)
  exact fun U _ hu => ⟨U,Subset.rfl,hu⟩

theorem shatter_spread {μ : Finset V → ℝ} (h : Follows S T q ε)
    (hq : 0 < q) (h1 : q ≤ 1) (hε : 0 ≤ ε) (hR : 0 < R) (hs : Spread R μ)
    (hbudget : (rounds (Fintype.card V) : ℝ) * 2^24 ≤ q / Fintype.card B * R) :
    mass μ (fun U => ¬ Shatter S T U) ≤ 4*ε := by
  let D (U : Finset V) := ¬ Shatter S T U
  let ν (U : Finset V) := if D U then μ U else 0
  have hn (U) : 0 ≤ ν U := by unfold ν; split <;> simp [hs.nn]
  have hc : Cap R ν id := by
    refine ⟨hn,fun U => le_trans (sum_le_sum fun W _ => ?_) (hs.cap U)⟩
    change (if U ⊆ W then ν W else 0) ≤ _
    unfold ν
    split_ifs <;> simp [hs.nn]
  by_cases ht : 0 < mass μ D
  · have hm := hit_subprobability hc ht (by exact sum_congr rfl fun U _ => by by_cases h : D U <;> simp [ν,h]) (fun x _ => card_le_univ x) hR hbudget (rate_le_one h1 B)
    have hh := (mass_subset (P := Hit id ν)
      (ber_nn (by positivity : 0 ≤ q/Fintype.card B) (rate_le_one h1 B)) (Q :=
      fun U : Finset V => ∃ E ⊆ U, ¬ Shatter S T E) (by
        rintro U _ ⟨E,hE,hs⟩
        unfold ν at hE
        split at hE
        · exact ⟨E,hs,by assumption⟩
        · exact (lt_irrefl _ hE).elim)).trans (bad_subset h hq h1)
    change mass μ D ≤ _
    linarith
  · exact (le_of_not_gt ht).trans (by positivity)

end Frag
