import RawClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {k t b a m q : α → ℕ}

def Lines (Γ : Ctx α) (c f : ∀ x, Line (k x) (t x) (b x)) : Prop :=
  ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
    ∀ i : ∀ y, Fin (b (g y)*(2*k (g y))+t (g y)), Fast Δ (fun y => (i y).val) →
    Fast Δ (fun y => (c (g y) (i y)).val) ∧ Fast Δ (fun y => (f (g y) (i y)).val)

def Access (Γ : Ctx α) (v : ∀ x, Fin (m x) → Bool) : Prop :=
  ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
    ∀ i : ∀ y, Fin (m (g y)), Fast Δ (fun y => (i y).val) →
    Test Δ (fun y => v (g y) (i y) = true)

theorem viewTime (p : ∀ x, Routes (Fin (m x)) (q x) (t x))
    (c f : ∀ x, Line (k x) (t x) (b x))
    (w : ∀ x, Fin (q x) → Mix (k x) (t x) (b x) (a x))
    (v : ∀ x, Fin (m x) → Bool) (r : ∀ x, Row (q x) (b x) (a x))
    (kt : Domain Γ (fun x => Fin (k x))) (tt : Domain Γ (fun x => Fin (t x)))
    (qt : Fast Γ q) (at' : Fast Γ a) (hv : Access Γ v)
    (hr : Fast Γ (fun x => Radix.key _ (r x))) (h : Lines Γ c f)
    (hp : ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
      ∀ i : ∀ y, Fin (q (g y)), ∀ j : ∀ y, Fin (t (g y)),
      Fast Δ (fun y => (i y).val) → Fast Δ (fun y => (j y).val) →
      Fast Δ (fun y => (p (g y) (i y) (j y)).val))
    (hw : ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
      ∀ i : ∀ y, Fin (q (g y)), Fast Δ (fun y => (i y).val) →
      ∀ j : ∀ y, Addresses (k (g y)) (b (g y)) (a (g y)),
        Fast Δ (fun y => Radix.key _ (j y)) →
      Fast Δ (fun y => (w (g y) (i y) (j y)).val))
    (bt : Fast Γ b) :
    Fast Γ (fun x => viewSum (p x) (fun l => (c x,f x,w x l)) (v x) (r x)) := by
  have h1 := Fast.parts (v:=r) hr (qt.mul at')
  have h2 := Fast.parts (v:=fun x => (r x).2) h1.2 at'
  have ki : Domain Γ (fun x => Fin (2*k x)) :=
    ⟨(Fast.num 2).mul kt.length,(Small.num 2).mul kt.bound,
      fun x => Nat.mul_pos (by decide : 0 < 2) (kt.pos x)⟩
  unfold viewSum matrixTotal
  apply tt.natSum
  intro β Δ g e j hj
  apply Fast.mul
  · have u := hp e (fun y => (r (g y)).2.1) j (e.fast h2.1) hj
    have d := hv e (fun y => p (g y) (r (g y)).2.1 (j y)) u
    apply (d.select (.num 1) (.num 0)).congr
    intro x; by_cases w : v (g x) (p (g x) (r (g x)).2.1 (j x)) = true <;> simp [w]
  apply (ki.extend e).natSum
  intro γ Ξ z ez i hi
  have ee := e.comp ez
  let l (x : γ) := ((r (g (z x))).1,(r (g (z x))).2.2)
  have hl := combine (a:=fun x => (l x).1) (b:=fun x => (l x).2)
    (ee.fast h1.1) (ee.fast h2.2) (ee.fast at')
  have ha := combine (a:=i) (b:=l) hi hl (ee.fast (bt.mul at'))
  exact rawTime (fun x => c (g (z x))) (fun x => f (g (z x))) (h ee)
    (fun x => w (g (z x)) (r (g (z x))).2.1) l i (fun x => j (z x))
    (ee.fast kt.length) (ee.fast h1.1) hi (ez.fast hj)
    (hw ee (fun x => (r (g (z x))).2.1) (ee.fast h2.1) (fun x => (i x,l x)) ha)

end
end PriceTime
