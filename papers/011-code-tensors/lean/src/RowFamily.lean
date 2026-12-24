import Hidden
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A]
  {S P : R → Type} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (P i)]
  (F : ∀ i, Scheme A (S i) (P i))

def encode : (R → A) × (∀ i, S i) ↪ (∀ i, P i) where
  toFun x i := (F i).send (x.1 i) (x.2 i)
  inj' := by
    intro x y h
    have H (i) := (F i).disjoint _ _ _ _ (congrFun h i)
    exact Prod.ext (funext fun i => (H i).1) (funext fun i => (H i).2)

omit [Fintype R] [DecidableEq R] in
theorem encode_add (x y : (R → A) × (∀ i, S i)) :
    encode F (x+y) = encode F x + encode F y :=
  funext fun i => (F i).add _ _ _ _

def qualified (c : ℝ) : Finset R := univ.filter (fun i => c ≤ (F i).height)

def view (c : ℝ) (x : ∀ i, P i) (i : R) := (F i).proj c (x i)

variable [∀ i, Fintype (S i)]
theorem count_visible (c : ℝ) (x : R → A) (y : ∀ i, P i) :
    (∑ z : ∀ i, S i, if view F c (encode F (x,z)) = y then (1:ℕ) else 0) =
      ∏ i, (F i).multiplicity c (x i) (y i) := by
  simp only [Scheme.multiplicity]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  by_cases e : view F c (encode F (x,z)) = y
  · rw [if_pos e]
    symm
    exact prod_eq_one fun i _ => if_pos (congrFun e i)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    rw [if_neg e]
    symm
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem count_matching (c : ℝ) (x w : R → A) (s : ∀ i, S i) :
    (∑ z : ∀ i, S i, if view F c (encode F (x,z)) = view F c (encode F (w,s))
        then (1:ℕ) else 0) =
      if readRows (qualified F c) x = readRows (qualified F c) w
      then ∏ i, (F i).kernelSize c else 0 := by
  rw [count_visible]
  have E (i) : view F c (encode F (w,s)) i = (F i).see c (w i) (s i) := rfl
  simp_rw [E,Scheme.conditional_count]
  split
  · rename_i h
    exact prod_congr rfl fun i _ => if_pos fun hi =>
      congrFun h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i.val) (if_neg (fun e => hi (e (mem_filter.mp i.property).2)))

end Candidate.Row
