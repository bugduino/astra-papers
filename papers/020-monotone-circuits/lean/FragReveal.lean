import FragRegions
import SparsePrefix

/-! Independent revelation of disjoint blocks and the label-count moment. -/
noncomputable section
namespace Frag
open Comparison Finset
open Sparse (ref flip ref_insert)
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  {p b : ℝ} {D E : Finset V}

lemma ref_const (p : ℝ) (D : Finset V) (x : ℝ) : ref p D (fun _ => x) = x := by
  simp [ref,← sum_mul,ber_sum]

lemma ref_mono (hp : 0 ≤ p) (h1 : p ≤ 1) {f g : Finset V → ℝ}
    (h : ∀ U ⊆ D, f U ≤ g U) : ref p D f ≤ ref p D g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _ inter_subset_right) (ber_nn hp h1 _)

lemma ref_add (p : ℝ) (D : Finset V) (f g : Finset V → ℝ) :
    ref p D (fun U => f U + g U) = ref p D f + ref p D g := by
  simp only [ref,mul_add,sum_add_distrib]

lemma ref_scale (p : ℝ) (D : Finset V) (f : Finset V → ℝ) (c : ℝ) :
    ref p D (fun U => f U * c) = ref p D f * c := by
  simp [ref,← mul_assoc,← sum_mul]

lemma ref_split (hp : 0 < p) (hd : Disjoint D E) (f : Finset V → ℝ) :
    ref p (D ∪ E) f = ref p D (fun U => ref p E (fun W => f (U ∪ W))) := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [ref,← sum_mul (f := ber p),ber_sum]
  | @insert v D hv ih =>
    have h := disjoint_insert_left.mp hd
    rw [insert_union, ref_insert p hp _ v (by simp [hv,h.1]), ih h.2, ref_insert p hp _ v hv]
    unfold ref Sparse.flip
    refine sum_congr rfl fun U _ => congrArg (ber p U * ·) ?_
    rw [mul_sum _ _ (1-p),mul_sum _ _ p,← sum_add_distrib]
    refine sum_congr rfl fun W _ => ?_
    dsimp only
    rw [insert_union]
    ring

lemma ref_count (hp : 0 < p) (D : Finset V) (b : ℝ) :
    ref p D (fun U => b^U.card) = (1-p+p*b)^D.card := by
  induction D using Finset.induction_on with
  | empty => simp [ref,ber_sum]
  | @insert v D hv ih =>
    rw [ref_insert p hp _ v hv,card_insert_of_not_mem hv,pow_succ,← ih,← ref_scale]
    unfold ref Sparse.flip
    refine sum_congr rfl fun U _ => congrArg (ber p U * ·) ?_
    dsimp only
    rw [card_insert_of_not_mem (show v ∉ U ∩ D by simp [hv]),pow_succ]
    ring

def taskMean (A : Task V B) (p : ℝ) (R : Finset (V → B)) (D W : Finset V) :=
  ref p D (fun U => A.loss R (W ∪ U))

end Frag
