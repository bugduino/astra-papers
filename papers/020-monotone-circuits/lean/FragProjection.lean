import FragGroup

/-! Marginals of product laws under injections and intersections. -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V U X Y : Type*} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  [Fintype X] [Fintype Y] [DecidableEq Y] {q p : ℝ} {μ ν : Finset V → ℝ}

lemma push_event (w : X → ℝ) (f : X → Y) (P : Y → Prop) :
    mass (push w f) P = mass w (fun x => P (f x)) := by
  rw [mass_ind,push_sum,mass_ind]
  rfl

omit [DecidableEq V] in
lemma ber_contains (hq : 0 < q) (T : Finset V) :
    mass (ber q) (fun W => T ⊆ W) = q^T.card := by
  classical
  convert contains hq T using 1
  exact sum_congr rfl fun W _ => by by_cases h : T ⊆ W <;> simp [h]

/-- Upper-containment probabilities characterize a law on finite sets. -/
lemma by_contains (h : ∀ T : Finset V,
    mass μ (fun W => T ⊆ W) = mass ν (fun W => T ⊆ W)) : μ = ν := by
  let S := univ.filter (fun W => μ W ≠ ν W)
  by_contra hn
  have hs : S.Nonempty := by
    obtain ⟨W,hw⟩ := Function.ne_iff.mp hn
    exact ⟨W,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  obtain ⟨T,ht,hmax⟩ := S.exists_max_image card hs
  have hh := h T
  have he : (∑ W, ((if T ⊆ W then μ W else 0) - (if T ⊆ W then ν W else 0))) = 0 := by
    rw [sum_sub_distrib]
    apply sub_eq_zero.mpr
    refine Eq.trans ?_ (hh.trans ?_)
    all_goals exact sum_congr rfl fun W _ => by by_cases h : T ⊆ W <;> simp [h]
  rw [sum_eq_single T] at he
  · exact (mem_filter.mp ht).2 (sub_eq_zero.mp (by simpa using he))
  · intro W _ hn
    by_cases hw : T ⊆ W
    · have h' : μ W = ν W := by
        by_contra hbad
        exact hn (eq_of_subset_of_card_le hw (hmax _ (mem_filter.mpr ⟨mem_univ _,hbad⟩))).symm
      simp [h']
    · simp [hw]
  · simp

def proj (e : V ↪ U) (W : Finset U) := univ.filter fun i => e i ∈ W

omit [Fintype U] [DecidableEq V] in
lemma map_subset_proj (e : V ↪ U) (W : Finset U) (T : Finset V) :
    T.map e ⊆ W ↔ T ⊆ proj e W := by
  constructor
  · exact fun h i hi => mem_filter.mpr ⟨mem_univ _,h (mem_map.mpr ⟨i,hi,rfl⟩)⟩
  · intro h i hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp (h hv)).2

lemma project_ber (hq : 0 < q) (e : V ↪ U) : push (ber q) (proj e) = ber q := by
  apply by_contains
  intro T
  rw [push_event]
  simp_rw [← map_subset_proj]
  rw [ber_contains hq,ber_contains hq,card_map]

lemma meet_ber (hp : 0 < p) (hq : 0 < q) :
    push (fun a : Finset V × Finset V => ber p a.1 * ber q a.2) (fun a => a.1 ∩ a.2)
      = ber (p*q) := by
  apply by_contains
  intro T
  rw [push_event, ber_contains (mul_pos hp hq),mul_pow,← ber_contains hp T,← ber_contains hq T]
  unfold mass
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun W _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases hw : T ⊆ W <;> by_cases hu : T ⊆ U <;> simp [subset_inter_iff,hw,hu]

end Frag
