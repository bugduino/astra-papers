import Forward
import Restriction
import Models

/-! Exact contraction of j rows by arbitrary product weights. We use
j successive directional derivatives, costing at most 3^j times the
original number of multiplications. This avoids any regularity or
total degree hypothesis on intermediate polynomials. -/
noncomputable section
namespace Candidate
open MvPolynomial Finset
open scoped Classical
variable {R Q : Type} [DecidableEq R] [Fintype Q]

def smallLabel (S : Finset R) (a : S → Q) : R × Q →₀ ℕ :=
  ∑ i : S, Finsupp.single (i.val,a i) 1

def smallWeight (v : R → Q → ℂ) (S : Finset R) (a : S → Q) : ℂ :=
  ∏ i : S, v i.val (a i)

variable {S : Finset R} {i : R}

def peel (i : R) (S : Finset R) (a : ↥(insert i S) → Q) : Q × (S → Q) :=
  (a ⟨i,mem_insert_self i S⟩,fun j => a ⟨j.val,mem_insert_of_mem j.property⟩)

theorem peel_bijective (hi : i ∉ S) : Function.Bijective (peel (Q := Q) i S) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    funext j
    rcases j with ⟨j,hj⟩
    rcases mem_insert.mp hj with rfl|h'
    · exact congrArg Prod.fst h
    · exact congrFun (congrArg Prod.snd h) ⟨j,h'⟩
  · rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_coe,card_insert_of_not_mem hi,pow_succ']

omit [Fintype Q] in
theorem peel_eq (hi : i ∉ S) (v : R → Q → ℂ) (a : ↥(insert i S) → Q) :
    smallWeight v (insert i S) a =
        v i (peel i S a).1 * smallWeight v S (peel i S a).2 ∧
    smallLabel (insert i S) a =
        Finsupp.single (i,(peel i S a).1) 1 + smallLabel S (peel i S a).2 := by
  let b : R → Q := fun j => if h : j ∈ insert i S then a ⟨j,h⟩ else (peel i S a).1
  have B (j : ↥(insert i S)) : b j.val = a j := dif_pos j.property
  have W (T : Finset R) : smallWeight v T (fun j => b j.val) =
      ∏ j ∈ T, v j (b j) := by rw [← prod_attach]; rfl
  have M (T : Finset R) : smallLabel T (fun j => b j.val) =
      ∑ j ∈ T, Finsupp.single (j,b j) 1 := by rw [← sum_attach]; rfl
  have lhs : (fun j : ↥(insert i S) => b j.val) = a := funext B
  have rhs : (fun j : S => b j.val) = (peel i S a).2 :=
    funext fun j => B ⟨j.val,mem_insert_of_mem j.property⟩
  have one : b i = (peel i S a).1 := B ⟨i,mem_insert_self i S⟩
  have w := W (insert i S)
  have m := M (insert i S)
  rw [lhs,prod_insert hi,one,← W,rhs] at w
  rw [lhs,sum_insert hi,one,← M,rhs] at m
  exact ⟨w,m⟩

omit [Fintype Q] [DecidableEq R] in
theorem small_off (hi : i ∉ S) (a : S → Q) (b : Q) : smallLabel S a (i,b) = 0 := by
  rw [smallLabel, Finsupp.finset_sum_apply]
  apply sum_eq_zero
  intro j _
  have h : j.val ≠ i := fun e => hi (e ▸ j.property)
  simp [Finsupp.single_apply,h]

theorem contracted_coefficient {s : ℕ} {p : Poly (R × Q)} (hp : Costs s p)
    (v : R → Q → ℂ) (T : Finset R) :
    ∃ q : Poly (R × Q), Costs (3^T.card*s) q ∧
      ∀ d : R × Q →₀ ℕ, (∀ i ∈ T, ∀ b, d (i,b) = 0) →
      coeff d q = ∑ a : T → Q, smallWeight v T a * coeff (d + smallLabel T a) p := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨p,by simpa using hp,?_⟩
    intro d _
    simp [smallWeight,smallLabel]
  | insert i S hi ih =>
    obtain ⟨q,hq,E⟩ := ih
    refine ⟨direction (fun b => (i,b)) (v i) q,?_,?_⟩
    · rw [card_insert_of_not_mem hi,pow_succ',mul_assoc]
      exact direction_cost _ _ hq
    · intro d hd
      let F := fun z : Q × (S → Q) => v i z.1 * (smallWeight v S z.2 *
          coeff (d + Finsupp.single (i,z.1) 1 + smallLabel S z.2) p)
      calc
        _ = ∑ z, F z := by
          rw [direction,coeff_sum,Fintype.sum_prod_type]
          apply sum_congr rfl
          intro b _
          rw [coeff_smul,smul_eq_mul,coeff_fresh (hd i (mem_insert_self _ _) b), E, mul_sum]
          · intro j hj a
            have h : i ≠ j := fun e => hi (e ▸ hj)
            simp [hd j (mem_insert_of_mem hj),Finsupp.single_apply,h]
        _ = _ := by
          let e := Equiv.ofBijective _ (peel_bijective (Q := Q) hi)
          rw [← Equiv.sum_comp e F]
          apply sum_congr rfl
          intro a _
          have z := peel_eq hi v a
          simp only [F,e,Equiv.ofBijective_apply,z.1,z.2,mul_assoc,add_assoc]
end Candidate
