import JoinedLevel
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  {I : Finset R} {r t s K B : ℕ} {v : ℝ}

namespace HalfCode
variable (M : HalfCode R A r)
theorem empty_joined (hi : I.card+t=r) (hj : I.card = 0)
    (u : R → A → ℂ) (h : MixedMovingBound A t (3^I.card*s) K B v)
    (x : ArrayOn ↥Iᶜ A) (hx : x ∈ Joined s K (Partitions B)) :
    (∑ i : ↥M.words, block u I i.val * ‖x (M.read Iᶜ i)‖)^2 ≤ v * mass x := by
  have E : Fintype.card ↥Iᶜ = 2*t := by rw [Fintype.card_coe,card_compl,M.size]; omega
  rw [hj,pow_zero,one_mul] at h
  have G := h _ E x (subset_closure hx)
  have Z (i : ↥M.words) : block u I i.val = 1 := by rw [block,card_eq_zero.mp hj,prod_empty]
  simp only [Z,one_mul]
  apply G.indexed E (M.read Iᶜ)
  rintro i _ j _ ⟨S,hs,e⟩
  let f := Function.Embedding.subtype (· ∈ Iᶜ)
  apply (M.half (S.map f) (by rw [card_map,hs]; omega)).1
  funext k
  obtain ⟨a,ha,eq⟩ := mem_map.mp k.property
  change i.val k.val = j.val k.val
  rw [← eq]
  exact congrFun e ⟨a,ha⟩
end HalfCode
end Candidate
