import Restrict
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
variable {β : Type} {Δ : Ctx β} {g : β → α}
 {I J K L : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (J x)] [∀ x, Radix (K x)] [∀ x, Radix (L x)]
 {n m : α → ℕ}
open Astra.Build

instance radixUnit : Radix Unit := ⟨_,Fintype.equivFin _⟩

structure Fit (Γ : Ctx α) (I : α → Type) [∀ x, Radix (I x)] : Prop where
  len : Fast Γ (fun x => Radix.size (I x))
  bd : Small Γ (fun x => Radix.size (I x))

lemma Domain.fit (h : Domain Γ I) : Fit Γ I := ⟨h.length,h.bound⟩
lemma Fit.extn (h : Fit Γ I) (e : Ext Γ Δ g) : Fit Δ (fun y => I (g y)) :=
  ⟨e.fast h.len,e.small h.bd⟩
lemma Fit.fixed (T : Type) [Radix T] : Fit Γ (fun _ => T) := ⟨.num _,.num _⟩
lemma Fit.fin (h : Fast Γ n) (s : Small Γ n) : Fit Γ (fun x => Fin (n x)) := ⟨h,s⟩
lemma Fit.sum (i : Fit Γ I) (j : Fit Γ J) : Fit Γ (fun x => I x ⊕ J x) :=
  ⟨i.len.add j.len,i.bd.add j.bd⟩
lemma Fit.prod (i : Fit Γ I) (j : Fit Γ J) : Fit Γ (fun x => I x × J x) :=
  ⟨i.len.mul j.len,i.bd.mul j.bd⟩
lemma Fit.card [∀ x,Fintype (I x)] (i : Fit Γ I) : Fast Γ (fun x => Fintype.card (I x)) :=
  i.len.congr fun x => (Fintype.card_fin _).symm.trans (Fintype.card_congr (@Radix.code (I x) _)).symm

abbrev KeyT (Γ : Ctx α) {I : α → Type} [∀ x, Radix (I x)] (f : ∀ x,I x) :=
  Fast Γ (fun x => Radix.key _ (f x))
def MapT (Γ : Ctx α) {I J : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (J x)]
    (v : ∀ x, I x → J x) : Prop :=
  ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y, I (g y),
    KeyT Δ i → KeyT Δ (fun y => v (g y) (i y))

variable {v : ∀ x, I x → J x} {u : ∀ x, J x → K x}
theorem MapT.extn (p : MapT Γ v) (e : Ext Γ Δ g) :
    MapT Δ (fun y => v (g y)) := fun _ _ _ a => p (e.comp a)
theorem MapT.use (p : MapT Γ v) (i : ∀ x, I x) (t : KeyT Γ i) : KeyT Γ (fun x => v x (i x)) :=
  p (g:=id) ⟨fun h => h,fun h => h⟩ i t
lemma MapT.comp (a : MapT Γ u) (b : MapT Γ v) :
    MapT Γ (fun x => u x ∘ v x) := fun _ _ _ e i t => a e _ (b e i t)
lemma MapT.idn : MapT Γ (fun x => @id (I x)) := fun _ _ _ _ _ t => t
lemma MapT.const {a : ∀ x, J x} (h : KeyT Γ a) :
    MapT Γ (fun x (_ : I x) => a x) := fun _ _ _ e _ _ => e.fast h
lemma MapT.left : MapT Γ (fun x => @Sum.inl (I x) (J x)) := by
  intro β Δ g e i h
  exact h.congr fun _ => (keyInl _).symm
lemma MapT.right (s : Fit Γ I) : MapT Γ (fun x => @Sum.inr (I x) (J x)) := by
  intro β Δ g e i h
  apply ((e.fast s.len).add h).congr
  intro y; simp [keyInr,add_comm]
lemma MapT.join {f : ∀ x,I x → K x} {b : ∀ x,J x → K x} (s : Fit Γ I)
    (a : MapT Γ f) (c : MapT Γ b) : MapT Γ (fun x => Sum.elim (f x) (b x)) := by
  intro β Δ g e i h
  let P (y : β) := Radix.key _ (i y) < Radix.size (I (g y))
  have test : Test Δ P := h.lt (e.fast s.len)
  apply test.branch
  · have l (y : Subtype P) : ∃ z, i y.val = Sum.inl z := by
      have hy := y.property; unfold P at hy
      cases he : i y.val with
      | inl z => exact ⟨_,rfl⟩
      | inr z => rw [he,keyInr] at hy; omega
    choose z hz using l
    simp only [hz,Sum.elim_inl]
    have w := Ext.only Δ P
    exact a (e.comp w) z ((w.fast h).congr fun y => by rw [hz,keyInl])
  · let Q := fun y => ¬ P y
    have r (y : Subtype Q) : ∃ z, i y.val = Sum.inr z := by
      have hy := y.property; unfold Q P at hy
      cases he : i y.val with
      | inr z => exact ⟨_,rfl⟩
      | inl z => rw [he,keyInl] at hy; exact False.elim (hy (Radix.code z).isLt)
    choose z hz using r
    simp only [hz,Sum.elim_inr]
    have w := Ext.only Δ Q
    apply c (e.comp w) z
    apply ((w.fast h).sub (w.fast (e.fast s.len))).congr
    intro y; simp [hz,keyInr]
lemma MapT.map {b : ∀ x,K x → L x} (s : Fit Γ I) (d : Fit Γ J)
    (a : MapT Γ v) (c : MapT Γ b) : MapT Γ (fun x => Sum.map (v x) (b x)) := by
  have eq (x) : Sum.map (v x) (b x) =
      Sum.elim (Sum.inl ∘ v x) (Sum.inr ∘ b x) := funext fun i => by cases i <;> rfl
  simp only [eq]
  exact join s (left.comp a) ((right d).comp c)

end
end PriceTime
