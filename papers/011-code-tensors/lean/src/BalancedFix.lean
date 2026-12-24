import BalancedSupport
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {I : Finset R}
  {r t : ℕ}

def fixAt (D : Finset R) (b : D → A) (x : ArrayOn R A) : ArrayOn ↥Dᶜ A :=
  fun y => x (mergeRows D b y)

theorem fix_cost (D : Finset R) (b : D → A) (x : ArrayOn R A)
    {s K : ℕ} (hx : x ∈ closure {x | Arithmetic s K x}) :
    fixAt D b x ∈ closure {x | Arithmetic (3^D.card*s) K x} := by
  let v (i : R) (a : A) := if h : i ∈ D then if a = b ⟨i,h⟩ then (1:ℂ) else 0 else 0
  have E : fixAt D b x = stationary D v x := by
    funext y
    rw [stationary,sum_eq_single_of_mem b (mem_univ _)]
    · have H : smallWeight v D b = 1 :=
        prod_eq_one fun i _ => by simp [v,i.property]
      rw [H,one_mul]; rfl
    · intro a _ ha
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
      have H : smallWeight v D a = 0 :=
        prod_eq_zero (mem_univ i) (by simp [v,i.property,hi])
      rw [H,zero_mul]
  rw [E]
  exact stationary_sums D v s K hx

omit [DecidableEq A] in
theorem fix_energy (D : Finset R) (x : ArrayOn R A) :
    ∑ b, mass (fixAt D b x) = mass x := by
  simpa only [mass,fixAt,Fintype.sum_prod_type] using
    Equiv.sum_comp (pairLabels D).symm (fun i => ‖x i‖^2)

namespace HalfCode
variable (M : HalfCode R A r)
theorem pin_overlap (hi : I.card ≤ r) (P : Finset ↥I) (a : I → A)
    (D : Finset ↥Iᶜ) (x : ArrayOn ↥Iᶜ A) :
    overlap (M.contract I (pin P a 0)) x =
    ∑ b, ∑ y ∈ M.pinnedWords P a D b, ‖fixAt D b x y‖ := by
  unfold overlap
  rw [← Equiv.sum_comp (pairLabels D).symm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [pinnedWords,sum_filter]
  apply sum_congr rfl
  intro y _
  change ‖M.contract I (pin P a 0) (mergeRows D b y)‖ * ‖fixAt D b x y‖ = _
  rw [M.pinned_support hi]
  split <;> simp_all only [norm_zero,zero_mul,norm_one,one_mul,if_false,if_true]

theorem pin_energy (hi : I.card ≤ r) (P : Finset ↥I) (a : I → A) :
    mass (M.contract I (pin P a 0)) = (Fintype.card A : ℝ)^(r-P.card) := by
  have h := card_le_univ P
  rw [Fintype.card_coe] at h
  rw [M.contract_mass hi,pin_mass]
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero,one_pow,one_mul,Fintype.card_coe,← pow_add]
  rw [show r-I.card+(I.card-P.card) = r-P.card by omega]

end HalfCode
end Candidate
