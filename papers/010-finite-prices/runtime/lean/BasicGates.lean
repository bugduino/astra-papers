import Climb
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

variable {X : α → Type} {f : ∀ x,X x → Build.BitVec (I x)}
 {b : ∀ x,X x → Build.BitVec (J x)} {c : ∀ x,X x → Build.BitVec (K x)}
 {v : ∀ x,Block (f x) (b x) (n x)}

lemma KeyT.l {a : ∀ x,I x} (h : KeyT Γ a) : KeyT Γ (fun x => (Sum.inl (a x) : I x ⊕ J x)) :=
  (MapT.left (J:=J)).use a h
lemma KeyT.r {a : ∀ x,J x} (d : Fit Γ I) (h : KeyT Γ a) :
    KeyT Γ (fun x => (Sum.inr (a x) : I x ⊕ J x)) :=
  (MapT.right d).use a h
lemma Wired.bitConst {z : α → Bool} (d : Fit Γ I) (h : KeyT Γ z) :
    Wired Γ (fun x => Build.constant (f x) (z x)) := by
  have p := KeyT.r (a:=fun _ => (0 : Fin 1)) d (.num _)
  have q := fixedMap (!·) (a:=z) h
  exact ⟨MapT.const p, MapT.const (combine (a:=fun x => !(z x))
    (b:=fun x => (Sum.inr 0 : I x ⊕ Fin 1)) q p (d.sum (.fixed _)).len)⟩
lemma Wired.binary0 (op : Bool → Bool → Bool) {u : ∀ x,X x → Build.BitVec (Unit ⊕ Unit)} :
    Wired Γ (fun x => binary (u x) (.inl ()) (.inr ()) op) := by
  let v := binary (fun _ : Unit => fun _ : Unit ⊕ Unit => true) (.inl ()) (.inr ()) op
  exact ⟨MapT.fixed v.read,MapT.fixed (gates v)⟩
lemma Wired.logic {a b : ∀ x,X x → Bool} {v : ∀ x,Single (f x) (a x) (n x)}
    {u : ∀ x,Single (f x) (b x) (m x)} (p : Wired Γ v) (q : Wired Γ u)
    (d : Fit Γ I) (hn : FinT Γ n) (hm : FinT Γ m) (op : Bool → Bool → Bool) :
    Wired Γ (fun x => Build.gate (v x) (u x) op) := by
  unfold Build.gate
  exact (p.join q d (.fixed _) hn hm).next (binary0 op) d (.fixed _) (hn.plus hm) (.fixed _)
lemma Wired.tri {a b c : ∀ x,I x} (d : Fit Γ I) (ha : KeyT Γ a) (hb : KeyT Γ b)
    (hc : KeyT Γ c) (op : Bool → Bool → Bool → Bool) :
    Wired Γ (fun x => triple (f x) (a x) (b x) (c x) op) := by
  unfold triple
  apply same
  apply logic _ _ d (.fixed _) (.fixed _)
  all_goals
    apply logic _ _ d (.fixed _) (.fixed _)
    · exact select (MapT.const ha)
    · apply logic _ _ d (.fixed _) (.fixed _)
      · exact select (MapT.const hb)
      · exact select (MapT.const hc)
lemma Wired.zero (d : Fit Γ I) (w : FinT Γ n) :
    Wired Γ (fun x => fixed (f x) (n x) 0) := by
  unfold fixed
  have k : FinT Γ (fun x => Fintype.card (Fin (n x))) := by simpa
  apply weaken _ d (k.times (.fixed _)) w
  apply post
  · apply batch d (.fixed _) w (.fixed _)
    intro β Δ g e j t
    apply bitConst (d.extn e)
    have z (i : ℕ) : Cert.digitAt i 0 = Cert.digitAt 0 0 := by
      induction i <;> simp_all [Cert.digitAt]
    exact (Fast.num _).congr fun y => congrArg (Radix.key Bool) (z _).symm
  · exact MapT.pair (.fixed _) MapT.idn (MapT.const (.num _))

end
end PriceTime
