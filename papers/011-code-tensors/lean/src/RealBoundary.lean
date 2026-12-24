import RealWires
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical
variable {I A T V X Y : Type}
  (L : T → I → V) (f : T → X → I → A) (g : V → Y → I → A)
variable [Fintype I] [DecidableEq I] [Fintype T] [Fintype V] [Fintype A]
  [DecidableEq A] [AddCommGroup A] [Fintype X] [Fintype Y]
  (D : Finset I) (P : ((T → I → A) × (V → I → A)) → ℂ)
  (z : (T → I → A) × (V → I → A)) (σ : Box.Flips (fun _ : T × I => A))

def Matches : Prop :=
  ∀ p : (T → I → A) × (V → I → A), ‖P (z+p)‖ =
    if ((∀ t, ∃ x, f t x = p.1 t) ∧ (∀ v, ∃ y, g v y = p.2 v)) then 1 else 0

def factor (w : Legal L f g) :=
  Box.unitSign σ (taken L f g w) * P (z + wire L (outputs L f g w) (taken L f g w))

omit [DecidableEq I] [Fintype A] in
theorem factor_norm (M : Matches f g P z) (w : Legal L f g) :
    ‖factor L f g P z σ w‖ = 1 := by
  rw [factor,norm_mul,Box.sign_norm,one_mul,M,recovers]
  exact if_pos ⟨fun t => ⟨w.val.1 t,rfl⟩,fun v => ⟨w.val.2 v,rfl⟩⟩

omit [DecidableEq I] [Fintype A] in
theorem detected (hl : ∀ i, Function.Injective (fun t => L t i))
    (M : Matches f g P z) (e : Outside L → A) (u : T × I → A)
    (hu : P (z + wire L e u) ≠ 0) : ∃ w : Legal L f g, outputs L f g w = e ∧ taken L f g w = u := by
  apply (recovers_iff L f g hl e u).mp
  by_contra h
  exact hu (norm_eq_zero.mp ((M _).trans (if_neg h)))

theorem real_boundary (hl : ∀ i, Function.Injective (fun t => L t i))
    (H : UniqueInputs L f g D) (M : Matches f g P z) :
    Box.boundary (L := fun _ : T × I => A) (wire L) P z σ =
      boundarySum L f g (factor L f g P z σ) := by
  funext e
  by_cases he : ∃ w, outputs L f g w = e
  · obtain ⟨w,rfl⟩ := he
    rw [signed_value L f g D H,Box.boundary,sum_eq_single (taken L f g w)]
    · rfl
    · intro u _ hne
      by_cases hu : P (z + wire L (outputs L f g w) u) = 0
      · rw [hu,mul_zero]
      obtain ⟨v,hv,ht⟩ := detected L f g P z hl M _ _ hu
      exact (hne (ht.symm.trans (congrArg (taken L f g) (output_injective L f g D H hv)))).elim
    · simp
  · have E : boundarySum L f g (factor L f g P z σ) e = 0 :=
      sum_eq_zero fun w _ => if_neg (fun hw => he ⟨w,hw⟩)
    rw [E,Box.boundary]
    apply sum_eq_zero
    intro u _
    have H0 : P (z + wire L e u) = 0 := by
      by_contra hu
      obtain ⟨w,hw,_⟩ := detected L f g P z hl M _ _ hu
      exact he ⟨w,hw⟩
    rw [H0,mul_zero]

end Candidate.Row.Net
