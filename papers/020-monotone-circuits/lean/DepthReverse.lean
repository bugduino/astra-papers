import DepthGroups

/-! Querying the fragments in reverse order. Temporary answers are
kept in the query record while all alternatives are allowed to
choose a new compatible earlier history. -/
noncomputable section
namespace Comparison.Depth
open Finset Frag
open scoped Classical

variable {I M B : Type} [DecidableEq I] [DecidableEq M]
    {j n : ℕ} {p : Finset I} {z : I → B}
    {P : Finset I → (I → B) → ℕ → Prop}

def Call (P : Finset I → (I → B) → ℕ → Prop) (p : Finset I) (z : I → B)
    (j n i : ℕ) (F : Finset (I × M)) (y : I × M → B) :=
  ∀ q w l, p ⊆ q → Agrees p z w → l + i ≤ j + n →
    q.card + j ≤ p.card + l → dom F ⊆ q → (∀ e ∈ F, y e = w e.1) →
    Route P q w l

lemma call_step (P : Finset I → (I → B) → ℕ → Prop) (p : Finset I) (z : I → B)
    (j n i l : ℕ) :
    Step l (Call (M:=M) P p z j n i) (Call P p z j n (i+l)) := by
  intro F y G hl hh q w m hp hz hm hq hf hy
  apply Route.batch (dom G)
  intro w' hw
  obtain ⟨y',hcall,hval⟩ := hh (fun e => w' e.1) (fun e he =>
    ((hw _ (hf (mem_image_of_mem Prod.fst (mem_inter.mp he).2))).symm.trans
      (hy _ (mem_inter.mp he).2).symm))
  have hcard : (dom G).card ≤ l := card_image_le.trans hl
  exact hcall _ _ _ (hp.trans subset_union_left)
    (fun e he => (hz _ he).trans (hw _ (hp he))) (by omega)
    (by have := card_union_le q (dom G); omega) subset_union_right hval

omit [DecidableEq M] in
theorem finish_call (h : Finish (Call (M:=M) P p z j n) n) :
    Route P p z j := by
  obtain ⟨i,L,hi,F,hF,h⟩ := h
  apply Route.batch (dom F)
  intro w hw
  obtain ⟨y,hy,hval⟩ := h (fun e => w e.1)
  have hc : (dom F).card ≤ L := card_image_le.trans hF
  exact hy _ _ _ subset_union_left hw (by omega)
    (by have := card_union_le p (dom F); omega) subset_union_right hval

end Comparison.Depth
