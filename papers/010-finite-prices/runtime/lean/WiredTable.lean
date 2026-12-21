import PlaceTime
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

open Astra.Cert.Ternary
variable {h : α → ℕ} {p : ∀ x,Packing (l x) (k x) (a x) (2*h x)}

lemma tableFit (hl : FinT Γ l) (hk : FinT Γ k) (ht : FinT Γ t) (hb : FinT Γ b)
    (u : FinT Γ w) (d : FinT Γ D) (s : Small Γ (fun x => 512^(D x)))
    (y : FinT Γ n) (v : Small Γ (fun x => 2^(n x))) :
    FinT Γ (fun x => batchCost (l x) (k x) (t x) (b x) (n x) (D x) (w x)) :=
  (hl.times (foldFit hk ht hb u d s)).plus (hb.times (u.plus (tensorFit y u (fourSize v))))
theorem wiredTable [∀ x,Fintype (I x)]
    (z : Fit Γ I) (hl : FinT Γ l) (hk : FinT Γ k) (ht : FinT Γ t) (hb : FinT Γ b)
    (ha : FinT Γ a) (u : FinT Γ w) (d : FinT Γ D) (s : Small Γ (fun x => 512^(D x)))
    (y : Domain Γ (fun x => Fin (2*h x))) (v : Small Γ (fun x => 2^(2*h x))) (m : Fast Γ h)
    {r : ∀ x, Routes (I x) (l x) (t x)}
    {q : ∀ x, Batch (l x) (k x) (t x) (b x) (a x) (2*h x)}
    (ok : ∀ x,Placed (q x).p) (c : Lines Γ (fun x => (q x).c) (fun x => (q x).e))
    (f : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y,Fin (l (g y)),
      KeyT Δ i → MapT Δ (fun y => r (g y) (i y)))
    (g0 : NatRead Γ (fun x j => ((q x).H j).val))
    (x1 : ∀ x,t x ≤ 256^D x) (x2 : ∀ x,b x * (2*k x) ≤ 256^D x) :
    Wired Γ (fun x => Build.table (r x) (q x) (w x) (x1 x) (x2 x)) := by
  let k2 := (Fit.fixed (Γ:=Γ) (Fin 2)).times hk
  let middle := hl.prod ((hb.prod k2).prod u)
  let pre := foldFit hk ht hb u d s
  let post := u.plus (tensorFit y.fit u (fourSize v))
  let g := (fitCard hl).times pre
  let o := (fitCard hb).times post
  let p := hl.prod ha
  unfold Build.table
  apply Wired.same
  apply Wired.weaken _ z (g.plus o) (tableFit hl hk ht hb u d s y.fit v)
  apply Wired.post
  · apply Wired.next _ _ z middle g o
    · apply Wired.batch z ((hb.prod k2).prod u) hl pre
      intro β Δ g e i k
      apply foldTime (z.extn e) (hk.extn e) (ht.extn e) (hb.extn e) (u.extn e)
        (d.extn e) (e.small s) _ (f e i k)
      intro γ Ξ r h; exact c (e.comp h)
    · apply Wired.batch middle (p.prod u) hb post
      intro β Δ g e i k
      let S := (hl.prod k2).prod u
      apply Wired.inputs _ _ (S.extn e) (middle.extn e) (post.extn e)
      · apply packedTime (hl.extn e) (hk.extn e) (ha.extn e) (fun y => ok (g y))
          (y.extend e) (e.small v) (e.fast m) (u.extn e)
        intro γ Ξ r l j b
        have a3 := Fit.vec y.fit (Fin 3) (r:=4) (by simp) (fourSize v)
        exact Signed.ofNat (g0 (e.comp l) (fun x => (i (r x),j x))
          (combine (a:=fun x => i (r x)) (b:=j) (l.fast k) b ((a3.extn (e.comp l)).len)))
      · let W := u.extn e
        let K := k2.extn e
        exact MapT.pair (((hb.prod k2).prod u).extn e)
          ((MapT.fst K).comp (MapT.fst W))
          (MapT.pair W (MapT.pair K (MapT.const k) ((MapT.snd K).comp (MapT.fst W)))
            (MapT.snd W))
  · exact MapT.pair (p.prod u) ((MapT.fst p).comp (MapT.fst u))
      (MapT.pair u ((MapT.snd p).comp (MapT.fst u)) (MapT.snd u))

end
end PriceTime
