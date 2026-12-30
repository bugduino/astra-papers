import Competitors

noncomputable section
namespace Candidate.Mask
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [DecidableEq A]
  {r : ℕ} {I T K : Finset R} {S : R → Finset A} {n θ : ℝ}
  {C : HalfCode R A r} {V : Finset ↥C.words}

/-- A family with a common prescription on T and restricted omitted letters. -/
def Fibre (I : Finset R) (S : R → Finset A) (T : Finset R)
    (V : Finset ↥C.words) : Prop :=
  (∀ x ∈ V, kept I S x.val) ∧
  ∀ x ∈ V, ∀ y ∈ V, ∀ i ∈ T, x.val i = y.val i

omit [DecidableEq A] in
theorem completion (f : Fibre I S T V) (dis : Disjoint T I)
    (lo : r ≤ T.card + I.card) (hi : T.card ≤ r)
    (p : 0 < θ) (inv : θ*n = 1) (level : ∏ i ∈ I, θ * (S i).card ≤ 1) :
    (V.card : ℝ) ≤ n^(r-T.card) := by
  obtain ⟨U,hu,hc,H⟩ := light I (fun i => θ * (S i).card) (fun _ _ => by positivity)
    level (r-T.card) (by omega)
  let g (x : ↥V) (i : ↥U) : ↥(S i.val) :=
    ⟨x.val.val i.val, f.1 x.val x.property i.val (hu i.property)⟩
  have inj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    apply (C.half (T ∪ U) (by rw [card_union_of_disjoint (dis.mono_right hu),hc]; omega)).1
    funext i
    rcases mem_union.mp i.property with h|h
    · exact f.2 _ x.property _ y.property _ h
    · exact congrArg Subtype.val (congrFun he ⟨i.val,h⟩)
  have bound := Fintype.card_le_of_injective g inj
  rw [Fintype.card_pi,Fintype.card_coe] at bound
  have count : V.card ≤ ∏ i ∈ U, (S i).card := by
    simpa only [Fintype.card_coe,prod_coe_sort U (fun i => (S i).card)] using bound
  rw [prod_mul_distrib,prod_const,hc] at H
  apply le_of_mul_le_mul_left _ (pow_pos p (r-T.card))
  rw [← mul_pow, inv, one_pow]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast count) (by positivity)).trans H

/-- Cost of all possible next words, given at most s previously required letters
at each masked position. A reused cell is free, a fresh cell costs θ. -/
theorem nextWord (f : Fibre I S T V) (dis : Disjoint T I)
    (lo : r ≤ T.card + I.card) (hi : T.card + K.card ≤ r)
    (ki : Disjoint K I) (kt : Disjoint K T)
    (p : 0 < θ) (inv : θ*n = 1) (level : ∏ i ∈ I, θ * (S i).card ≤ 1)
    (U : R → Finset A) (s : ℕ) (size : ∀ i ∈ K, (U i).card ≤ s) :
    (∑ x ∈ V, ∏ i ∈ K, if x.val i ∈ U i then (1:ℝ) else θ) ≤
      ((s:ℝ)+1)^K.card * n^(r-T.card-K.card) := by
  have hn : 0 < n := pos_of_mul_pos_right (by rw [inv]; norm_num : 0 < θ*n) p.le
  induction K using Finset.induction_on generalizing T V with
  | empty =>
    simpa using completion f dis lo (by simpa using hi) p inv level
  | @insert i K ni ih =>
    rw [card_insert_of_not_mem ni] at hi ⊢
    obtain ⟨ii,ki'⟩ := disjoint_insert_left.mp ki
    obtain ⟨it,kt'⟩ := disjoint_insert_left.mp kt
    have sz : ∀ a ∈ K, (U a).card ≤ s := fun a ha => size a (mem_insert_of_mem ha)
    let g (x : ↥C.words) := ∏ a ∈ K, if x.val a ∈ U a then (1:ℝ) else θ
    have gn (x) : 0 ≤ g x := prod_nonneg fun _ _ => by split <;> positivity
    let B := ((s:ℝ)+1)^K.card * n^(r-T.card-(K.card+1))
    have cheap : θ * (∑ x ∈ V, g x) ≤ B := by
      refine (mul_le_mul_of_nonneg_left (ih f dis lo (by omega) ki' kt' sz) p.le).trans ?_
      dsimp [B]
      rw [show r-T.card-K.card = (r-T.card-(K.card+1))+1 by omega, pow_succ]
      exact le_of_eq (by linear_combination ((s:ℝ)+1)^K.card * n^(r-T.card-(K.card+1)) * inv)
    have old (a : A) : (∑ x ∈ V, if x.val i = a then g x else 0) ≤ B := by
      rw [← sum_filter]
      have h : Fibre I S (insert i T) (V.filter (fun x => x.val i = a)) := by
        refine ⟨fun x hx => f.1 x (mem_filter.mp hx).1, ?_⟩
        intro x hx y hy z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        · exact f.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z hz
      have c := card_insert_of_not_mem it
      have b := ih h (disjoint_insert_left.mpr ⟨ii,dis⟩) (by omega) (by omega) ki'
        (disjoint_insert_right.mpr ⟨ni,kt'⟩) sz
      rw [show r-(insert i T).card-K.card = r-T.card-(K.card+1) by omega] at b
      exact b
    calc
      _ ≤ ∑ x ∈ V, (θ*g x + ∑ a ∈ U i, if x.val i = a then g x else 0) := by
        apply sum_le_sum
        intro x _
        rw [prod_insert ni]
        change (if x.val i ∈ U i then (1:ℝ) else θ) * g x ≤ _
        by_cases hx : x.val i ∈ U i
        · simp only [hx, if_true, one_mul, sum_ite_eq, add_le_iff_nonpos_left,
            le_add_iff_nonneg_left]
          exact mul_nonneg p.le (gn x)
        · simp [hx]
      _ ≤ B + ∑ _a ∈ U i, B := by
        rw [sum_add_distrib, ← mul_sum, sum_comm (s := V)]
        exact add_le_add cheap (sum_le_sum (fun a _ => old a))
      _ ≤ B + s * B := by
        rw [sum_const, nsmul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (by exact_mod_cast size i (mem_insert_self i K)) (by unfold B; positivity))
      _ = _ := by unfold B; rw [pow_succ]; ring
end Candidate.Mask
