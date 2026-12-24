import Products
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Forward differentiation of a shared straight-line program. Each
binary product gives one original and two derivative products. -/
noncomputable section
namespace Candidate
open MvPolynomial Finset
open scoped Classical
variable {σ Q : Type} [Fintype Q]

theorem Available.weaken {L : List (Poly σ)} {p} (h : Available L p) (x : Poly σ) :
    Available (x::L) p := by
  induction h with
  | wire hx => exact .wire (List.mem_cons_of_mem _ hx)
  | input _ => exact .input _
  | scalar _ => exact .scalar _
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | scale _ _ h₁ => exact .scale _ h₁

theorem Available.zero (L : List (Poly σ)) : Available L 0 := by
  simpa using Available.scalar (L := L) 0

theorem Available.sum {ι : Type} (L : List (Poly σ)) (t : Finset ι) (p : ι → Poly σ)
    (h : ∀ i, Available L (p i)) : Available L (∑ i ∈ t, p i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | insert i s hi ih => rw [sum_insert hi]; exact .add (h i) ih

def direction (f : Q → σ) (v : Q → ℂ) (p : Poly σ) : Poly σ :=
  ∑ a, v a • (pderiv (f a) p)

variable (f : Q → σ) (v : Q → ℂ)

theorem direction_mul (p q : Poly σ) :
    direction f v (p*q) = direction f v p * q + p * direction f v q := by
  simp only [direction,pderiv_mul,smul_add,sum_add_distrib,sum_mul,mul_sum,smul_mul_assoc,
    mul_smul_comm]

theorem available_dir {L M : List (Poly σ)}
    (h : ∀ x ∈ L, Available M x ∧ Available M (direction f v x))
    {p} (hp : Available L p) : Available M p ∧ Available M (direction f v p) := by
  induction hp with
  | wire hx => exact h _ hx
  | input i =>
    refine ⟨.input _,Available.sum _ _ _ ?_⟩
    intro a
    apply Available.scale
    rw [pderiv_X,Pi.single_apply]
    split
    · simpa using Available.scalar (L := M) 1
    · exact .zero _
  | scalar a =>
    exact ⟨.scalar _,by simpa [direction] using Available.zero M⟩
  | add _ _ h₁ h₂ =>
    refine ⟨.add h₁.1 h₂.1,?_⟩
    simpa [direction,smul_add,sum_add_distrib] using Available.add h₁.2 h₂.2
  | scale a _ h₁ =>
    refine ⟨.scale _ h₁.1,?_⟩
    have E (p : Poly σ) : direction f v (a • p) = a • direction f v p := by
      simp only [direction,Derivation.map_smul,Finset.smul_sum]
      exact sum_congr rfl fun _ _ => smul_comm _ _ _
    rw [E]
    exact .scale _ h₁.2

theorem forward {L : List (Poly σ)} (c : Circuit L) :
    ∃ M, Circuit M ∧ M.length = 3 * L.length ∧
      ∀ p ∈ L, Available M p ∧ Available M (direction f v p) := by
  induction c with
  | start => exact ⟨[],.start,rfl,by simp⟩
  | @step L p q c hp hq ih =>
    obtain ⟨M,cm,hlen,all⟩ := ih
    obtain ⟨a,da⟩ := available_dir f v all hp
    obtain ⟨b,db⟩ := available_dir f v all hq
    let x := p * q
    let y := direction f v p * q
    let z := p * direction f v q
    refine ⟨z::y::x::M,.step (.step (.step cm a b) (da.weaken x) (b.weaken x))
        ((a.weaken x).weaken y) ((db.weaken x).weaken y),?_,?_⟩
    · simp [hlen]; omega
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · rw [direction_mul]
        exact ⟨.wire (by simp [x]),.add (.wire (by simp [y])) (.wire (by simp [z]))⟩
      · obtain ⟨av,dv⟩ := all _ hu
        exact ⟨((av.weaken x).weaken y).weaken z,((dv.weaken x).weaken y).weaken z⟩

theorem direction_cost {s : ℕ} {p : Poly σ} (hp : Costs s p) :
    Costs (3*s) (direction f v p) := by
  obtain ⟨L,hL,hc,ha⟩ := hp
  obtain ⟨M,hm,hl,all⟩ := forward f v hL
  exact ⟨M,hm,hl.le.trans (Nat.mul_le_mul_left 3 hc),(available_dir _ _ all ha).2⟩

theorem coeff_fresh {d : σ →₀ ℕ} {i : σ} (hi : d i = 0) (p : Poly σ) :
    coeff d (pderiv i p) = coeff (d+Finsupp.single i 1) p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add,coeff_add,coeff_add,hp,hq]
  | monomial m a =>
    rw [pderiv_monomial,coeff_monomial,coeff_monomial]
    by_cases h : m = d + Finsupp.single i 1
    · subst m; simp [hi]
    rw [if_neg h]
    split
    next e =>
      by_cases hm : m i = 0
      · simp [hm]
      exfalso
      apply h
      rw [← e,tsub_add_cancel_of_le]
      exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hm)
    next => rfl

end Candidate
