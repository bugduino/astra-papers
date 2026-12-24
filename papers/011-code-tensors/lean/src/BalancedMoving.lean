import BalancedFix
import FromZero

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {I : Finset R}
  {r t : ℕ}

namespace HalfCode
variable (M : HalfCode R A r)

theorem pin_moving (hi : I.card ≤ r) (P : Finset ↥I) (a : I → A)
    (D : Finset ↥Iᶜ) (size : P.card + D.card + t = r) (even : Dᶜ.card = 2*t)
    {s K : ℕ} {ε : ℝ} (h : MovingBound A t (3^D.card*s) K (ε*(Fintype.card A : ℝ)^t))
    (x : ArrayOn ↥Iᶜ A) (hx : x ∈ closure {x | Arithmetic s K x}) :
    overlap (M.contract I (pin P a 0)) x ^ 2 ≤ ε * mass (M.contract I (pin P a 0)) * mass x := by
  let f (b : D → A) := ∑ y ∈ M.pinnedWords P a D b, ‖fixAt D b x y‖
  have E (b : D → A) : (f b)^2 ≤ ε * (Fintype.card A : ℝ)^t * mass (fixAt D b x) :=
    h ↥Dᶜ (by rw [Fintype.card_coe,even]) _ (fix_cost D b x hx) _ (M.pin_separates P a D b size)
  have B := sum_le_sum (s := univ) (fun b _ => E b)
  rw [← mul_sum,fix_energy] at B
  rw [M.pin_overlap hi,M.pin_energy hi]
  apply (sum_squared f).trans
  apply (mul_le_mul_of_nonneg_left B (Nat.cast_nonneg _)).trans
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,
    show r-P.card = D.card+t by omega,pow_add]
  exact le_of_eq (by ring)

omit [Fintype A] [DecidableEq A] in
include M in
theorem balanced_fix (hi : I.card ≤ r) (P : Finset ↥I) (hP : P.card = I.card / 2) :
    ∃ D : Finset ↥Iᶜ, D.card ≤ 1 ∧ P.card + D.card + Iᶜ.card / 2 = r ∧
      Dᶜ.card = 2*(Iᶜ.card / 2) := by
  have E : Iᶜ.card = 2*r - I.card := by rw [card_compl,M.size]
  obtain ⟨D,_,hd⟩ := exists_subset_card_eq
    (s := (univ : Finset ↥Iᶜ)) (n := Iᶜ.card % 2)
    (by rw [card_univ,Fintype.card_coe];omega)
  refine ⟨D,by omega,by omega,?_⟩
  rw [card_compl,Fintype.card_coe]
  omega

end HalfCode
end Candidate
