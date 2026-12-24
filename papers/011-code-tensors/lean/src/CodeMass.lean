import CodeBlock
noncomputable section
namespace Candidate
open Finset
open scoped Classical

theorem injective_energy {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (F : A → B) (hf : Function.Injective F) (z : A → ℂ) :
    mass (fun b => ∑ a, if F a = b then z a else 0) = mass z := by
  let G (b : B) : ℂ := ∑ a, if F a = b then z a else 0
  have E (a : A) : G (F a) = z a := by
    classical
    simp [G,hf.eq_iff]
  change ∑ b, ‖G b‖^2 = _
  rw [← sum_subset (subset_univ (univ.image F)) (f := fun b => ‖G b‖^2) ?_,sum_image hf.injOn]
  · simp only [E,mass]
  · intro b _ h
    have H (a : A) : F a ≠ b := fun he => h (mem_image.mpr ⟨a,mem_univ _,he⟩)
    simp [G,H]

namespace HalfCode
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q]
variable {r n t : ℕ} (C : HalfCode R Q r) {I K L : Finset R}
variable {X Y : Type} [Fintype X] [Fintype Y] (a : (↥(∅ : Finset R) → Q))
  (e : X ≃ (K → Q)) (v : Y ≃ (L → Q)) (z : ↥C.words → ℂ) {J : Fin n ↪ R}

omit [Fintype Q] [DecidableEq Q] [Fintype X] [Fintype Y] in
theorem label_inj (hi : I.card ≤ r) (s : Chart I K L ∅ J r) :
    Function.Injective (fun w : ↥C.words =>
      (e.symm (C.read K w),v.symm (C.read L w),w.val ∘ J)) := by
  have dis : Disjoint (K ∪ L) (univ.image J) := by
    apply disjoint_left.mpr
    intro x h h'
    obtain ⟨i,_,rfl⟩ := mem_image.mp h'
    exact (mem_union.mp h).elim (s.fresh i).2.2.1 (s.fresh i).2.2.2
  have hsz : r ≤ ((K ∪ L) ∪ univ.image J).card := by
    rw [card_union_of_disjoint dis,card_union_of_disjoint s.kl,card_image_of_injective _ J.injective,
      card_univ,Fintype.card_fin]
    have := s.size
    simp only [card_empty] at this
    omega
  intro w w' he
  simp only [Prod.mk.injEq,Equiv.apply_eq_iff_eq] at he
  apply C.determines hsz
  funext x
  rcases mem_union.mp x.property with h|h
  · rcases mem_union.mp h with h|h
    · exact congrFun he.1 ⟨x.val,h⟩
    · exact congrFun he.2.1 ⟨x.val,h⟩
  · obtain ⟨i,_,hx⟩ := mem_image.mp h
    change w.val x.val = w'.val x.val
    rw [← hx]
    exact congrFun he.2.2 i

theorem coded_energy (hi : I.card ≤ r) (s : Chart I K L ∅ J r) :
    Mask.energy (C.coded a e v z J) = mass z := by
  let F (w : ↥C.words) := (e.symm (C.read K w),v.symm (C.read L w),w.val ∘ J)
  have he := injective_energy F (C.label_inj e v hi s) z
  have h0 (w : ↥C.words) : C.read ∅ w = a := Subsingleton.elim _ _
  rw [← he,mass,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,F,Prod.mk.injEq,Equiv.symm_apply_eq,Mask.energy,coded,h0,
    true_and]

omit [DecidableEq Q] in
theorem weight_mass [Nonempty Q] (hi : I.card+t=r) (u : R → Q → ℂ)
    (unit : ∀ i ∈ I, mass (u i) = 1)
    (hz : ∀ w, ‖z w‖ = (Real.sqrt ((Fintype.card Q : ℝ)^t))⁻¹ * block u I w.val) :
    mass z = 1 := by
  obtain ⟨T,hd,hs⟩ := C.extra_exists I (by omega)
  have hm := C.block_mass hd.symm (by omega) u (fun _ => 1)
  rw [prod_eq_one unit,mul_one] at hm
  simp only [norm_one,one_mul] at hm
  have hT : T.card = t := by omega
  have F : mass (fun _ : T → Q => (1:ℂ)) = (Fintype.card Q : ℝ)^t := by
    simp [mass,Fintype.card_fun,Fintype.card_coe,hT]
  rw [F] at hm
  unfold mass
  simp_rw [hz,mul_pow,inv_pow,Real.sq_sqrt (show 0 ≤ (Fintype.card Q : ℝ)^t by positivity)]
  rw [← mul_sum,hm,inv_mul_cancel₀ (by positivity)]

end HalfCode
end Candidate
