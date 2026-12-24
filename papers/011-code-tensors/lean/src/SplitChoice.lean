import SplitParts
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [Nonempty A] {I : Finset R} {n r : ℕ}

namespace Layout
variable (F : Layout I n r)

theorem split_choice (hl : 2 ≤ Fintype.card ↥F.L) (hn : 0 < n)
    {x : ArrayOn ↥Iᶜ A} (h : ∃ T, Proper T ∧ Across T x) :
    ∃ s f, handles (F.asInput x) s f := by
  obtain ⟨T,ht,l,v,he⟩ := h
  let a := F.asInput (fun x => l (readRows T x))
  let b := F.asInput (fun x => v (readRows Tᶜ x))
  have E : F.asInput x = fun y w => a y w * b y w :=
    funext fun _ => funext fun _ => he _
  have B : depends (F.moving T) (F.rightSet T) a := F.dependent T l
  have C : depends (F.moving Tᶜ) (F.rightSet Tᶜ) b := F.dependent Tᶜ v
  have D : depends (F.moving T)ᶜ (fun i => ¬F.rightSet T i) b := by
    rw [← F.moving_compl]
    exact fun y y' b b' e h => C y y' b b' e (fun i a => h i (mem_compl.mp a))
  have BA : depends (F.moving Tᶜ)ᶜ (fun i => ¬F.rightSet Tᶜ i) a := by
    simpa only [F.moving_compl,compl_compl,rightSet,mem_compl,not_not] using B
  by_cases ea : (F.moving T).Nonempty
  · by_cases eb : (F.moving Tᶜ).Nonempty
    · have proper : Proper (F.moving T) := by
        refine ⟨ea,fun e => ?_⟩
        rw [moving_compl,e,compl_univ] at eb
        exact not_nonempty_empty eb
      rw [E]
      exact ⟨fun _ => True,fun _ => 0,⟨⟨0,hn⟩,trivial⟩,fun _ _ _ => rfl,
        fun z _ => ⟨_,proper,separate B D z⟩⟩
    · have N : Tᶜ.Nonempty := by
        by_contra hn
        exact ht.2 ((compl_eq_empty_iff _).mp (not_nonempty_iff_eq_empty.mp hn))
      rw [show F.asInput x = fun y w => b y w * a y w by rw [E]; simp [mul_comm]]
      exact stationary_only hl C eb (F.active_right Tᶜ N eb) BA
  · rw [E]
    exact stationary_only hl B ea (F.active_right T ht.1 ea) D
end Layout
end Candidate
