import Codes
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.AddChar

noncomputable section
namespace Candidate
open Finset
open scoped Classical

namespace Cut
variable {A T B : Type} [AddCommGroup A] [AddCommGroup T] [AddCommGroup B]
variable (C : Cut A T B)

/-- A cut is additive if adding two labels adds the corresponding words. -/
def Additive := ∀ p q, C.encode (p + q) = C.encode p + C.encode q

def codeMap (h : C.Additive) : (A × T) →+ B := AddMonoidHom.mk' C.encode h

@[simp] theorem code_apply (h : C.Additive) (x : A × T) : C.codeMap h x = C.encode x := rfl

variable [Fintype A] [Fintype T] [Fintype B]

/-- Index of the projected code in the ambient space. In a half-rate cut
|B|=|A| |T|², hence its quotient and the omitted fiber have equal size. -/
theorem index (h : C.Additive)
    (sz : Fintype.card B = Fintype.card A * Fintype.card T ^ 2) :
    Fintype.card (B ⧸ (C.codeMap h).range) = Fintype.card T := by
  let f := C.codeMap h
  have hf : Function.Injective f := C.encode.injective
  have hr : Fintype.card ↥f.range = Fintype.card A * Fintype.card T := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_congr (Equiv.ofInjective f hf)).symm
  have hh := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.range
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    hr, sz] at hh
  apply Nat.mul_right_cancel (show 0 < Fintype.card A * Fintype.card T by positivity)
  exact hh.symm.trans (by ring)

omit [Fintype A] [Fintype B] in
theorem translate_sum (h : C.Additive) (f : B → ℂ) (a : A) (t₀ : T) :
    (∑ t, f (C.encode (a,t₀) + C.encode (0,t))) = C.down f a := by
  simp_rw [← h (a,t₀), Prod.mk_add_mk, add_zero]
  exact Equiv.sum_comp (Equiv.addLeft t₀) (fun t => f (C.encode (a,t)))

omit [Fintype B] in
theorem coset_average (h : C.Additive) (f : B → ℂ) (b : B) :
    C.project f b = if b ∈ (C.codeMap h).range then
      (∑ t, f (b + C.encode (0,t))) / (Fintype.card T : ℂ) else 0 := by
  split
  next hb =>
    obtain ⟨⟨a,t⟩, rfl⟩ := AddMonoidHom.mem_range.mp hb
    rw [code_apply, translate_sum C h, project, up_on]
    rfl
  next hb =>
    exact C.up_off _ (fun hx => hb (AddMonoidHom.mem_range.mpr hx))
end Cut

namespace HalfCode
variable {R Q : Type} [Fintype R] [DecidableEq R] [AddCommGroup Q] [Fintype Q]
variable {r : ℕ} (C : HalfCode R Q r) {I T : Finset R}
variable (dis : Disjoint I T) (sz : I.card + T.card = r)

omit [AddCommGroup Q] in
include C sz in
theorem size_cut :
    Fintype.card (↥Iᶜ → Q) = Fintype.card (I → Q) * Fintype.card (T → Q)^2 := by
  simp only [Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
    ← pow_mul, ← pow_add]
  rw [C.size, show 2*r - I.card = I.card + T.card*2 by omega]

/-- Closure of the given word set under pointwise addition is sufficient. -/
theorem cut_additive
    (hc : ∀ u ∈ C.words, ∀ v ∈ C.words, u + v ∈ C.words) :
    (C.cut dis sz).Additive := by
  intro p q
  obtain ⟨u, rfl⟩ := (C.two_blocks dis sz).surjective p
  obtain ⟨v, rfl⟩ := (C.two_blocks dis sz).surjective q
  let w : ↥C.words := ⟨u.val + v.val,hc _ u.property _ v.property⟩
  change (C.cut dis sz).encode (C.read I w,C.read T w) =
    (C.cut dis sz).encode (C.read I u,C.read T u) +
    (C.cut dis sz).encode (C.read I v,C.read T v)
  rw [C.encoding, C.encoding, C.encoding]
  rfl
end HalfCode
end Candidate
