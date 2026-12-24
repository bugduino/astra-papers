import MassProjection
noncomputable section
namespace Candidate
open Submodule Finset
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B]

theorem mass_zero_array {x : A → ℂ} (h : mass x ≤ 0) : x = 0 := by
  funext a
  have E := (single_le_sum (f := fun i => ‖x i‖^2) (fun i _ => sq_nonneg _) (mem_univ a)).trans h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x a)])

theorem recover_linear (D : (A → ℂ) →ₗ[ℂ] (B → ℂ)) (E : Submodule ℂ (A → ℂ))
    (W : Submodule ℂ (B → ℂ)) {k : ℝ} (hk : 0 < k)
    (low : ∀ x ∈ E, ∀ w ∈ W, k * mass x ≤ mass (D x + w)) :
    ∃ L : (B → ℂ) →ₗ[ℂ] (A → ℂ),
        (∀ x ∈ E, ∀ w ∈ W, L (D x + w) = x) ∧ ∀ y, k * mass (L y) ≤ mass y := by
  let V := (E.map D) ⊔ W
  obtain ⟨P,memP,fixP,lenP⟩ := mass_projection V
  have rep (y) : ∃ x ∈ E, ∃ w ∈ W, D x + w = P y := by
    obtain ⟨_,⟨x,hx,rfl⟩,w,hw,h⟩ := mem_sup.mp (memP y)
    exact ⟨x,hx,w,hw,h⟩
  choose L hL T hT eq using rep
  have uniq (y x) (hx : x ∈ E) (w) (hw : w ∈ W) (he : D x + w = P y) : L y = x := by
    have H := low _ (E.sub_mem (hL y) hx) _ (W.sub_mem (hT y) hw)
    rw [map_sub,sub_add_sub_comm,eq,he,sub_self] at H
    rw [show mass (0 : B → ℂ) = 0 by simp [mass]] at H
    exact sub_eq_zero.mp (mass_zero_array (nonpos_of_mul_nonpos_right H hk))
  have A' (a b) : L (a+b) = L a + L b := by
    apply uniq _ _ (E.add_mem (hL a) (hL b)) _ (W.add_mem (hT a) (hT b))
    rw [map_add,add_add_add_comm,eq,eq,map_add]
  have C (z : ℂ) (a) : L (z • a) = z • L a := by
    apply uniq _ _ (E.smul_mem z (hL a)) _ (W.smul_mem z (hT a))
    rw [map_smul,← smul_add,eq,map_smul]
  refine ⟨⟨⟨L,A'⟩,C⟩,?_,?_⟩
  · intro x hx w hw
    exact uniq _ x hx w hw (fixP _ (mem_sup.mpr ⟨_,⟨x,hx,rfl⟩,w,hw,rfl⟩)).symm
  · intro y
    have H := low _ (hL y) _ (hT y)
    rw [eq] at H
    exact H.trans (lenP y)
end Candidate
