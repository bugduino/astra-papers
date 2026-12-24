import CharFree
noncomputable section
namespace Candidate.Row.Dual
open Finset
open scoped Classical
variable {I A : Type} [DecidableEq I] [AddCommGroup A]
variable [Fintype I] (H : AddSubgroup (I → A)) (D : Finset I)
  (h : Function.Bijective (fun x : H => readRows D x.val))

variable (o : I ↪ ℕ)

def Forward : Prop := ∀ (x y : H) (i : I),
  (∀ j ∈ D, o j ≤ o i → x.val j = y.val j) → x.val i = y.val i

include h in
omit [Fintype I] in
theorem future (c : Forward H D o) (i : I) (a : A) (j : I) (hj : o j < o i) :
    residual H D h (Pi.single i a) j = 0 := by
  let x : I → A := Pi.single i a
  let y := (chart H D h).symm (readRows D x)
  have hy : y.val j = (0 : H).val j := by
    apply c
    intro k hk he
    have ne : k ≠ i := fun e => (ne_of_lt (he.trans_lt hj)) (congrArg o e)
    have E : y.val k = x k := congrFun
      ((chart H D h).apply_symm_apply (readRows D x)) ⟨k,hk⟩
    rw [E]
    exact Pi.single_eq_of_ne ne _
  change x j - y.val j = 0
  rw [hy,show x j = 0 from Pi.single_eq_of_ne (fun e => (ne_of_lt hj) (congrArg o e)) _]
  exact sub_zero _

include h in
theorem reverse (c : Forward H D o) (i : I) (hi : i ∈ D) (φ ψ : checks H)
    (E : ∀ j ∈ Dᶜ, o i < o j → slot φ.val j = slot ψ.val j) :
    slot φ.val i = slot ψ.val i := by
  apply AddChar.ext
  intro a
  change φ.val (Pi.single i a) = ψ.val (Pi.single i a)
  rw [← on_residual H D h _ φ,← on_residual H D h _ ψ]
  apply agree
  intro j hj
  have hn : j ∉ D := fun he => hj (residual_zero H D h _ j he)
  apply E j (mem_compl.mpr hn)
  rcases lt_trichotomy (o i) (o j) with ht|ht|ht
  · exact ht
  · exact (hn ((o.injective ht) ▸ hi)).elim
  exact (hj (future H D h o c i a j ht)).elim

variable [Fintype A]

def letters (A : Type) [AddCommGroup A] [Fintype A] : AddChar A ℂ ≃ A :=
  Fintype.equivOfCardEq AddChar.card_eq

def port (φ : checks H) (i : I) := letters A (slot φ.val i)

include h in
theorem check_side (c : Forward H D o) :
    Function.Bijective (fun φ => readRows Dᶜ (port H φ)) ∧
    ∀ i ∈ D, ∀ φ ψ, (∀ j ∈ Dᶜ, o i < o j → port H φ j = port H ψ j) →
      port H φ i = port H ψ i := by
  constructor
  · exact ((Equiv.arrowCongr (Equiv.refl ↥Dᶜ) (letters A)).bijective.comp (dual_project H D h))
  · intro i hi φ ψ E
    apply congrArg (letters A)
    exact reverse H D h o c i hi φ ψ (fun j hj he => (letters A).injective (E j hj he))
end Candidate.Row.Dual
