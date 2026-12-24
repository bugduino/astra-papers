import CharSlot
noncomputable section
namespace Candidate.Row.Dual
open Finset
open scoped Classical
variable {I A : Type} [DecidableEq I] [AddCommGroup A]
variable [Fintype I] (H : AddSubgroup (I → A)) (D : Finset I)
  (h : Function.Bijective (fun x : H => readRows D x.val))

def complete (h : Function.Bijective (fun x : H => readRows D x.val)) (a : ↥Dᶜ → AddChar A ℂ) : checks H :=
  ⟨{ toFun := fun x => ∏ i : ↥Dᶜ, a i (residual H D h x i.val)
     map_zero_eq_one' := by
       have z := vanishes H D h 0
       change residual H D h 0 = 0 at z
       simp [z]
     map_add_eq_mul' := by
       intro x y
       simp only [residual_add, Pi.add_apply, AddChar.map_add_eq_mul,prod_mul_distrib] },
   fun x => by
     change (∏ i : ↥Dᶜ, a i (residual H D h x.val i.val)) = 1
     simp [vanishes H D h x]⟩

theorem on_free (a : ↥Dᶜ → AddChar A ℂ) (j : ↥Dᶜ) :
    slot (complete H D h a).val j.val = a j := by
  apply AddChar.ext
  intro u
  change (∏ i : ↥Dᶜ, a i (residual H D h (Pi.single j.val u) i.val)) = _
  rw [fixed H D h _ (mem_compl.mp j.property),prod_eq_single j]
  · simp
  · intro i _ ne
    have hij : i.val ≠ j.val := fun he => ne (Subtype.ext he)
    simp [Pi.single_apply,hij]
  · simp

omit [DecidableEq I] [Fintype I] in
theorem residual_zero (x : I → A) (i : I) (hi : i ∈ D) :
    residual H D h x i = 0 := by
  have E := congrFun ((chart H D h).apply_symm_apply (readRows D x)) ⟨i,hi⟩
  exact sub_eq_zero.mpr E.symm

omit [DecidableEq I] [Fintype I] in
theorem on_residual (x : I → A) (φ : checks H) : φ.val (residual H D h x) = φ.val x := by
  rw [residual,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_inv,φ.property,
    inv_one,mul_one]

include h in
theorem dual_project :
    Function.Bijective (fun φ : checks H => readRows Dᶜ (slot φ.val)) := by
  constructor
  · intro φ ψ E
    apply Subtype.ext
    apply AddChar.ext
    intro x
    rw [← on_residual H D h x φ,← on_residual H D h x ψ]
    apply agree
    intro i hi
    exact congrFun E ⟨i,mem_compl.mpr (fun he => hi (residual_zero H D h x i he))⟩
  · intro a
    exact ⟨complete H D h a,funext (on_free H D h a)⟩

end Candidate.Row.Dual
