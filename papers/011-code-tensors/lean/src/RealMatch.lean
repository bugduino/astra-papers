import RealBoundary
import RelativeBox
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical

variable {I A T V X Y : Type} [AddCommGroup A]

def On (F : X → I → A) (u : (I → A) → ℂ) :=
  ∀ p : I → A, ‖u p‖ = if ∃ x, F x = p then 1 else 0

def indicator (F : X → I → A) (s : (I → A) → ℂ) (p : I → A) :=
  if ∃ x, F x = p then s p else 0

omit [AddCommGroup A] in
theorem on_indicator (F : X → I → A) (s : (I → A) → ℂ) (h : ∀ p, ‖s p‖ = 1) :
    On F (indicator F s) := by
  intro p
  unfold indicator
  split <;> simp [h]

theorem on_tensor [Fintype T] {F : X → I → A} {u : (I → A) → ℂ}
    (hu : On F u) (b p : T → I → A) :
    ‖Box.ideal u (b+p)‖ = if ∀ t, ∃ x, F x - b t = p t then 1 else 0 := by
  have E (t : T) : ‖u ((b+p) t)‖ = if ∃ x, F x - b t = p t then 1 else 0 := by
    rw [hu]
    simp only [sub_eq_iff_eq_add,Pi.add_apply,add_comm (p t)]
  rw [Box.ideal,norm_prod]
  split
  · rename_i h
    exact prod_eq_one fun t _ => (E t).trans (if_pos (h t))
  · rename_i h
    obtain ⟨t,ht⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ t) ((E t).trans (if_neg ht))

theorem attaches [Fintype X] [Fintype Y] [DecidableEq A] [Fintype I] [Fintype T] [Fintype V] {F : X → I → A} {G : Y → I → A}
    {u v : (I → A) → ℂ} (hu : On F u) (hv : On G v)
    (z : (T → I → A) × (V → I → A)) :
    Matches (fun t x => F x - z.1 t) (fun w y => G y - z.2 w)
      (Box.attach (Box.ideal u) (Box.ideal v)) z := by
  intro p
  simp only [Box.attach,Prod.fst_add,Prod.snd_add,norm_mul,on_tensor hu,on_tensor hv]
  split_ifs <;> simp_all
end Candidate.Row.Net
