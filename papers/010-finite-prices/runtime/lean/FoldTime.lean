import HankelTime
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

variable {k t b a l D w : α → ℕ}

lemma foldFit (hk : FinT Γ k) (ht : FinT Γ t) (hb : FinT Γ b)
    (u : FinT Γ w) (d : FinT Γ D) (s : Small Γ (fun x => 512^(D x))) :
    FinT Γ (fun x => Cert.foldCost (k x) (t x) (b x) (D x) (w x)) :=
  ((ht.times (u.plus (workFit u))).plus (u.plus (tensorFit d u s))).plus
    ((hb.times ((Fit.fixed (Fin 2)).times hk)).times (workFit u))

theorem foldTime (z : Fit Γ I) (hk : FinT Γ k) (ht : FinT Γ t) (hb : FinT Γ b)
    (u : FinT Γ w) (d : FinT Γ D) (s : Small Γ (fun x => 512^(D x)))
    {c e : ∀ x,Line (k x) (t x) (b x)} (q : Lines Γ c e)
    {p : ∀ x,Fin (t x) → I x} (l : MapT Γ p)
    (x1 : ∀ x,t x ≤ 256^D x) (x2 : ∀ x,b x * (2*k x) ≤ 256^D x) :
    Wired Γ (fun x => folded (w x) (c x) (e x) (f x) (p x) (x1 x) (x2 x)) := by
  let a := (Fit.fixed (Γ:=Γ) (Fin 2)).times hk
  let r := hb.prod a
  let m := (hb.times a).plus ht
  have P : NatRead Γ (fun x j => (c x j).val) :=
    fun _ _ _ a i h => (q a i h).1
  have Q : NatRead Γ (fun x j => (e x j).val) :=
    fun _ _ _ a i h => (q a i h).2
  have read {β : Type} {Δ : Ctx β} {g : β → α} (b' : Ext Γ Δ g)
      {i : β → ℕ} (h : Fast Δ i) : Signed Δ (fun y => (readLine (c (g y)) (i y) : ℤ)) :=
    Signed.ofNat (lineAt (c:=fun y => c (g y)) (m.extn b')
      (fun _ _ _ u => P (b'.comp u)) h)
  let pre := u.plus (workFit u)
  let first := (fitCard ht).times pre
  let mid := u.plus (tensorFit d u s)
  let last := (fitCard r).times (workFit u)
  unfold Build.folded
  apply Wired.weaken _ z ((first.plus mid).plus last) (foldFit hk ht hb u d s)
  apply Wired.next _ _ z (r.prod u) (first.plus mid) last
  · apply Wired.next _ _ z (ht.prod u) first mid
    · apply Wired.batch z u ht pre
      intro β Δ g e i h
      let v := u.extn e
      apply Wired.weaken _ (z.extn e) (v.plus (scaleFit v v)) (pre.extn e)
      apply Wired.next _ _ (z.extn e) v v (scaleFit v v)
      · exact asNumTime (z.extn e) v (l e i h)
      · exact mulTime v _ (read e (i:=fun y => (i y).val) h)
    · apply hankelTime ht u d s _ _ (rankTime hk)
      · intro β Δ g r i h
        exact Signed.ofNat (lineAt (c:=fun y => e (g y)) (m.extn r)
          (fun _ _ _ u => Q (r.comp u)) h)
      · intro β Δ g r i h; exact h
  · apply Wired.batch (r.prod u) u r (workFit u)
    intro β Δ g a i h
    let v := u.extn a
    apply Wired.weaken _ ((r.prod u).extn a) (scaleFit v v) ((workFit u).extn a)
    apply Wired.inputs _ _ v ((r.prod u).extn a) (scaleFit v v)
    · exact mulTime v _ (read a (rankTime (b:=b) hk a i h))
    · exact MapT.pair v (MapT.const h) MapT.idn

end
end PriceTime
