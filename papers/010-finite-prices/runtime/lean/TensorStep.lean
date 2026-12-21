import BatchStore
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
open Astra.Build
variable {X : α → Type} {J K : Type} [Fintype J] [Fintype K] [Radix J] [Radix K]
  {n m w : α → ℕ} {r : ℕ}

omit [Fintype J] in
lemma insertTime (t : FinT Γ n) {j : α → J} (h : KeyT Γ j) :
    MapT Γ (fun x (v : Fin (n x) → J) => Fin.cons (α:=fun _ => J) (j x) v) := by
  intro β Δ g e i k
  let s := t.extn e
  apply MapT.table _ (s.plus (.fixed (Fin 1))) (.num _)
  have f := MapT.read (v:=i) s (.num _) k
  have p := MapT.finCases (z:=fun y => j (g y)) (e.fast h) f
  intro γ Ξ g' b l hl
  apply (p b l hl).congr
  intro y; dsimp only
  cases l y using Fin.cases <;> simp
theorem transformStep (t : FinT Γ n) (u : FinT Γ w)
    (s : Small Γ (fun x => r^(n x))) (a : K → J → ℤ)
    (hj : Fintype.card J ≤ r) (hk : Fintype.card K ≤ r)
    (f : ∀ x,(Fin (n x+1) → J) → X x → ℤ)
    (ih : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : β → J, KeyT Δ i →
      Wired Δ (fun y => transformBy (w (g y)) a hj hk (n (g y))
        (fun z => f (g y) (Fin.cons (i y) z)))) :
    Wired Γ (fun x => transformBy (w x) a hj hk (n x+1) (f x)) := by
  let d := t.plus (.fixed (Fin 1))
  have sp : Small Γ (fun x => r^(n x+1)) :=
    (s.mul (.num r)).mono fun x => (pow_succ _ _).le
  let A := Fit.vec t J hj s
  let B := Fit.vec t K hk s
  let C := Fit.vec d J hj sp
  let D := Fit.vec d K hk sp
  let m := (Fit.fixed (Γ:=Γ) J).prod (B.prod u)
  let h := FinT.transform t u s
  let b := (fitCard (Fit.fixed (Γ:=Γ) J)).times h
  let l := sumFit u (Fit.fixed (Fin r))
  let p := (fitCard D).times l
  simp only [transformBy.eq_2]
  apply Wired.weaken _ (C.prod u) (b.plus p) (FinT.transform d u sp)
  apply Wired.next _ _ (C.prod u) m b p
  · apply Wired.batch (C.prod u) (B.prod u) (.fixed _) h
    intro β Δ g e i k
    let v := u.extn e
    apply Wired.inputs (ih e i k) _ ((A.prod u).extn e) ((C.prod u).extn e) (h.extn e)
    exact MapT.pair v ((insertTime (t.extn e) (j:=i) k).comp (MapT.fst v)) (MapT.snd v)
  · apply Wired.batch m u D l
    intro β Δ g e i k
    let v := u.extn e
    let rj := Fit.fixed (Γ:=Δ) J
    have read := MapT.read (v:=i) (d.extn e) (.num _) k
    have head := read.use (fun _ => 0) (.num 0)
    have tail := (read.comp MapT.succ).table (t.extn e) (.num _)
    apply Wired.same
    apply Wired.weaken _ (m.extn e) (sumFit v (fitCard rj)) (l.extn e)
    apply weightedTime (m.extn e) v rj
    · intro γ Ξ l b j hj
      exact fixedSigned (fun z : K × J => a z.1 z.2)
        (a:=fun z => (i (l z) 0,j z)) (combine (a:=fun z => i (l z) 0)
        (b:=j) (b.fast head) hj (.num _))
    · intro γ Ξ l b j hj
      exact MapT.pair ((B.prod u).extn (e.comp b)) (MapT.const hj)
        (MapT.pair (v.extn b) (MapT.const (b.fast tail)) MapT.idn)

end
end PriceTime
