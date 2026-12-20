import Canonical
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {X I U P D T : Type} [Fintype X] [Fintype I] [Fintype U] [Fintype P]
  [Fintype D] [Fintype T] [Radix X] [Radix U] [Fintype (U → Bool)] {H : ℕ}

def untags (X : Type) [Fintype X] [Radix X] (y : U → Bool) : Option X :=
  let v := Radix.enum _ y
  if h : v.val < Fintype.card X then some ((Radix.enum X).symm ⟨v.val,h⟩) else none

lemma untagged (h : Fintype.card X ≤ Fintype.card (U → Bool)) (y : U → Bool) (x : X) :
    untags X y = some x ↔ y = Radix.inject h x := by
  simp only [untags]
  split
  · rw [Option.some.injEq,Equiv.symm_apply_eq]
    change _ ↔ y = (Radix.enum _).symm (Fin.castLE h (Radix.enum X x))
    rw [Equiv.eq_symm_apply]
    simp [Fin.ext_iff]
  · rename_i hn
    simp only [reduceCtorEq,false_iff]
    rintro rfl
    simp [Radix.inject] at hn

variable (A : X → Data I P D H) (extra : (T → Bool) → Prop)
def accepts (w : Layout I U P T → Bool) : Prop :=
  extra (fun t => w (.inr (.inr t))) ∧
  match untags X (fun u => w (.inr (.inl (.inl u)))) with
  | none => False
  | some x => (fun p => w (.inr (.inl (.inr p)))) = (A x).report (w ∘ Sum.inl)

theorem check_word (h : Fintype.card X ≤ Fintype.card (U → Bool)) (w : Layout I U P T → Bool) :
    word w ∈ tagged A (Radix.inject h) extra ↔ accepts A extra w := by
  simp only [tagged,mem_image,word_inj.eq_iff,exists_eq_right,mem_filter,mem_univ,true_and]
  unfold accepts
  refine and_congr_right (fun _ => ?_)
  let y (u : U) := w (.inr (.inl (.inl u)))
  constructor
  · rintro ⟨x,hx⟩
    have e : y = Radix.inject h x := funext fun i => congrFun hx (.inl i)
    rw [(untagged h _ _).mpr e]
    exact funext fun i => congrFun hx (.inr i)
  · split
    · simp
    · rename_i x hx
      intro he
      refine ⟨x,?_⟩
      funext i
      cases i with
      | inl i => exact congrFun ((untagged h _ _).mp hx) i
      | inr i => exact congrFun he i
#print axioms check_word
end
end Astra.Finite
