import BasicGates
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

open Astra.Cert
lemma MapT.finCases {z : ∀ x,I x} {r : ∀ x,Fin (n x) → I x}
    (h : KeyT Γ z) (u : MapT Γ r) :
    MapT Γ (fun x => (Fin.cases (motive:=fun _ => I x) (z x) (r x))) := by
  intro β Δ g e i k
  let P (y) := (i y).val = 0
  have t : Test Δ P := k.eq (.num 0)
  apply t.branch
  · apply ((Ext.only Δ P).fast (e.fast h)).congr
    intro y
    have hh : i y.val = 0 := Fin.ext y.property
    simp [hh]
  · let Q := fun y => ¬P y
    have d := Ext.only Δ Q
    have ne (y : Subtype Q) : i y.val ≠ 0 := fun h => y.property (congrArg Fin.val h)
    let j (y : Subtype Q) := (i y.val).pred (ne y)
    apply (u (e.comp d) j ((d.fast k).sub (.num 1))).congr
    intro y
    change Radix.key _ (r _ ((i y.val).pred _)) =
      Radix.key _ (Fin.cases (motive:=fun _ => I (g y.val)) _ _ (i y.val))
    conv_rhs => rw [← Fin.succ_pred (i y.val) (ne y)]
    rw [Fin.cases_succ]

abbrev Arg (n : ℕ) := Fin n ⊕ Fin n ⊕ Unit
lemma argFit (t : FinT Γ n) : Fit Γ (fun x => Arg (n x)) := t.sum (t.sum (.fixed _))
lemma MapT.succ : MapT Γ (fun x => @Fin.succ (n x)) :=
  fun _ _ _ _ _ h => h.add (.num 1)
lemma adcStep (t : FinT Γ n) (a b : ∀ x, X x → ℤ) (c : ∀ x,X x → Bool)
    (ih : Wired Γ (fun x => adc (n x) (fun y => a x y/2) (fun y => b x y/2)
      (fun y => carry (oddBit (a x y)) (oddBit (b x y)) (c x y)))) :
    Wired Γ (fun x => adc (n x+1) (a x) (b x) (c x)) := by
  have s := t.plus (.fixed (Fin 1))
  have p := argFit s
  have q := p.sum (.fixed (Unit ⊕ Unit))
  have r := (Fit.fixed (Γ:=Γ) (Fin 40)).times t
  have u := (Fit.fixed (Γ:=Γ) (Fin 40)).times s
  have aa : KeyT Γ (fun x => (Sum.inl 0 : Arg (n x+1))) := KeyT.l (.num 0)
  have bb : KeyT Γ (fun x => (Sum.inr (.inl 0) : Arg (n x+1))) :=
    KeyT.r s (KeyT.l (.num 0))
  have cc : KeyT Γ (fun x => (Sum.inr (.inr ()) : Arg (n x+1))) :=
    KeyT.r s (KeyT.r s (.num _))
  simp only [Build.adc]
  apply Wired.same
  apply Wired.weaken _ p ((Fit.fixed (Fin 40)).plus r) u
  apply Wired.post
  · apply Wired.next _ _ p q (.fixed _) r
    · apply Wired.keep _ p
      apply Wired.join _ _ p (.fixed _) (.fixed _) (.fixed _)
      · exact Wired.tri p aa bb cc _
      · exact Wired.tri p aa bb cc _
    · apply Wired.keep _ q
      apply Wired.inputs ih _ (argFit t) q r
      apply MapT.join t (MapT.left.comp (MapT.left.comp MapT.succ))
      apply MapT.join t (MapT.left.comp ((MapT.right s).comp (MapT.left.comp MapT.succ)))
      exact MapT.const (KeyT.r p (.num _))
  · exact MapT.finCases (KeyT.l (KeyT.r p (.num _))) (MapT.right q)

end
end PriceTime
