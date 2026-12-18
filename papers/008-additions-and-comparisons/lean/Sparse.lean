import Incidence
import Overlap
namespace Astra
noncomputable section
open Classical Finset Module Submodule MvPolynomial
variable {I J G : Type} [Fintype I] [Fintype J] [Fintype G]
variable {z h k : ℕ}

lemma pad_rows (l : List (V I)) (hn : l.length ≤ z) :
    ∃ B : Fin z → V I, (∀ w ∈ l, w ∈ Set.range B) ∧
      ∀ i, (univ.filter fun j => B j i ≠ 0).card =
            l.countP (fun w => decide (w i ≠ 0)) := by
  induction l generalizing z with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons w l ih =>
    cases z with
    | zero => simp at hn
    | succ z =>
      obtain ⟨A,hA,hc⟩ := ih (z:=z) (by simpa using hn)
      refine ⟨Fin.cons w A,?_,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact ⟨0,by simp⟩
        · obtain ⟨j,rfl⟩ := hA _ hv
          exact ⟨j.succ,by simp⟩
      · intro i
        have hci := hc i
        have count {X : Type} [Fintype X] (q : X → Prop) [DecidablePred q] :
            (univ.filter q).card = ∑ j : X, if q j then (1:ℕ) else 0 := by simp
        rw [count] at hci ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,List.countP_cons,hci]
        by_cases he : w i = 0 <;> simp [he,Nat.add_comm]

/-- Every sparse vector has a list of exactly h indices and values,
allowing zero-valued padding. -/
lemma slots [Nonempty G] (v : G → ℝ) (s : Finset G) (hc : s.card ≤ h) :
    ∃ (p : Fin h → G) (x : Fin h → ℝ), ∀ r : G → ℝ,
      (∑ j, r (p j) * x j) = ∑ i ∈ s, r i * v i := by
  induction s using Finset.induction_on generalizing h with
  | empty => exact ⟨fun _ => Classical.arbitrary _,0,by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_not_mem hi] at hc
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨p,x,hx⟩ := ih (h:=h) (by omega)
      exact ⟨Fin.cons i p,Fin.cons (v i) x,fun r =>
        by rw [Fin.sum_univ_succ,sum_insert hi]; simp [hx]⟩

abbrev Vars (I : Type) (z h k : ℕ) := (Fin k × Fin z) ⊕ (I × Fin h)
abbrev Pattern (I : Type) (z h : ℕ) := I → Fin h → Fin z

def component (p : Pattern I z h) (i : Fin k) (j : I) : Poly (Vars I z h k) :=
  ∑ r : Fin h, X (Sum.inl (i,p j r)) * X (Sum.inr (j,r))

lemma component_deg (p : Pattern I z h) (i : Fin k) (j : I) :
    (component p i j).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro r _
  refine (totalDegree_mul _ _).trans ?_
  simp

/-- All rank-k candidates in a short sparse span have a quadratic
description using k*z + |I|*h scalars and a discrete support pattern. -/
lemma parametrize (hz : 0 < z) (l : List (V I)) (hl : l.length ≤ z)
    (hs : ∀ i, l.countP (fun w => decide (w i ≠ 0)) ≤ h)
    (v : Fin k → V I) (hv : ∀ i, v i ∈ span ℝ {w | w ∈ l}) :
    ∃ (p : Pattern I z h) (x : V (Vars I z h k)),
      ∀ i j, eval x (component p i j) = v i j := by
  obtain ⟨B,hB,hc⟩ := pad_rows l hl
  haveI : Nonempty (Fin z) := ⟨⟨0,hz⟩⟩
  have hex (i : Fin k) : ∃ c : V (Fin z), ∑ j, c j • B j = v i :=
    (mem_span_range_iff_exists_fun ℝ).mp (span_mono (show {w | w ∈ l} ⊆ Set.range B from
      fun _ hw => hB _ hw) (hv i))
  choose c hn using hex
  choose p y hy using fun j => slots (fun a => B a j) (univ.filter fun a => B a j ≠ 0)
    ((hc j).le.trans (hs j))
  let x : V (Vars I z h k) := Sum.elim (fun a => c a.1 a.2) (fun a => y a.1 a.2)
  refine ⟨p,x,?_⟩
  intro i j
  have hh := congrFun (hn i) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  simp only [component,map_sum,map_mul,eval_X,x,Sum.elim_inl,Sum.elim_inr]
  rw [hy j (c i),← hh]
  exact sum_subset (filter_subset _ _) fun a ha ha' =>
    mul_eq_zero_of_right _ (not_not.mp (fun h => ha' (mem_filter.mpr ⟨ha,h⟩)))

#print axioms parametrize
end
end Astra
