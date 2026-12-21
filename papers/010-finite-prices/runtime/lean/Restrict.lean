import LiteralPlan
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
variable {p : α → Prop} {a : α → ℕ}
def only (Γ : Ctx α) (p : α → Prop) : Ctx (Subtype p) :=
  ⟨fun x => Γ.size x.val,fun x => Γ.args x.val⟩
lemma Ext.only (Γ : Ctx α) (p : α → Prop) :
    Ext Γ (PriceTime.only Γ p) Subtype.val := by
  have move {b} (h : Small Γ b) : Small (PriceTime.only Γ p) (fun x => b x.val) := by
    obtain ⟨_,r,s⟩ := h
    exact ⟨_,r,fun x => s x.val⟩
  refine ⟨?_,fun h => move h⟩
  rintro a ⟨c,r,t,w⟩
  exact ⟨c,fun x => r x.val,move t,move w⟩

lemma Test.guarded (h : Test Γ p) (b : Fast (only Γ p) (fun x => a x.val)) :
    Fast Γ (fun x => if p x then a x else 0) := by
  obtain ⟨c,r,t,_⟩ := h
  obtain ⟨u,i,⟨q,hq,tp⟩,⟨d,hd,wp⟩⟩ := b
  let v := Code.loop c (.val 0) u.tail.tail
  have w (x) : width (if p x then a x else 0) ≤ d (Γ.size x) + width 0 := by
    split
    · exact le_add_right (wp ⟨_,by assumption⟩)
    · omega
  refine ⟨v,?_,?_,⟨_,.sum hd (.num _),w⟩⟩
  · intro x; simp only [v,Code.run,r]
    split
    · exact i ⟨_,by assumption⟩
    · rfl
  · apply ((t.add (.num (width 0))).add (show Small Γ (fun x =>
        1+(1+q (Γ.size x))+(width 1+width 0+d (Γ.size x)+1)^2) from
        ⟨_,.sum (.sum (.num _) (.sum (.num _) hq))
          (.mul (.sum (.sum (.num _) hd) (.num _)) (.sum (.sum (.num _) hd) (.num _))),
          fun _ => le_of_eq (congrArg (_ + ·) (pow_two _))⟩)).mono
    intro x; simp only [v,Code.time,r,Code.run]
    split
    · rename_i h
      rw [sum_range_one]
      simp only [advance,Code.time,Code.run,List.tail_cons]
      have ht : u.time (Γ.args x) ≤ q (Γ.size x) := tp ⟨x,h⟩
      have hw : width (u.run (Γ.args x)) ≤ d (Γ.size x) := by
        rw [show u.run (Γ.args x) = a x from i ⟨x,h⟩]; exact wp ⟨x,h⟩
      gcongr
    · rw [sum_range_zero]; omega

lemma Test.branch (h : Test Γ p) (b : Fast (only Γ p) (fun x => a x.val))
    (d : Fast (only Γ (fun x => ¬p x)) (fun x => a x.val)) : Fast Γ a := by
  apply ((h.guarded (a:=a) b).add (h.not.guarded (a:=a) d)).congr
  intro x; split <;> simp_all only [not_true_eq_false, not_false_eq_true,if_false,if_true,
    add_zero,zero_add]

end
end PriceTime
