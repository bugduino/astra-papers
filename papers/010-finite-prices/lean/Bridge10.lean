import GraphWords
namespace Astra.Finite
noncomputable section
open Classical Finset
lemma Rate.reindex {X : Type} {P : X → Prop} {b : ℝ} {a : Fintype X} [d : Fintype X]
    (h : @Rate X a P b) : @Rate X d P b := by
  have he := Subsingleton.elim a d
  subst a
  exact h

lemma graph_ne {I P : Type} [Fintype I] [Fintype P] (p : (I → Bool) → P → Bool) :
    (graph p).Nonempty :=
  ⟨_,mem_image.mpr ⟨fun _ => false,mem_univ _,rfl⟩⟩

lemma report_size {P : Type} [Fintype P] [f : Fintype (P → Bool)] :
    Fintype.card (P → Bool) = 2^Fintype.card P := by
  have eq := Fintype.card_fun (α:=P) (β:=Bool)
  rw [Fintype.card_bool] at eq
  convert eq using 2
end
end Astra.Finite
