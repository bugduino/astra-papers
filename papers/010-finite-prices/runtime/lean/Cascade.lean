import Wiring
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

lemma Fit.plus {n m : α → ℕ} (h : Fit Γ (fun x => Fin (n x))) (s : Fit Γ (fun x => Fin (m x))) :
    Fit Γ (fun x => Fin (n x + m x)) := ⟨h.len.add s.len,h.bd.add s.bd⟩
lemma Fit.times {n m : α → ℕ} (h : Fit Γ (fun x => Fin (n x))) (s : Fit Γ (fun x => Fin (m x))) :
    Fit Γ (fun x => Fin (n x * m x)) := ⟨h.len.mul s.len,h.bd.mul s.bd⟩
lemma MapT.casePair {l : ∀ x,I x → Fin 3 → L x} {r : ∀ x,J x → Fin 3 → L x}
    (d : Fit Γ I) (h : MapT Γ (fun x (z : I x × Fin 3) => l x z.1 z.2))
    (q : MapT Γ (fun x (z : J x × Fin 3) => r x z.1 z.2)) :
    MapT Γ (fun x (z : (I x ⊕ J x) × Fin 3) => Sum.elim (l x) (r x) z.1 z.2) := by
  intro β Δ g e i k
  have t := Fast.parts (v:=i) k (.num _)
  let a := fun y => (i y).2
  have u := MapT.join (f:=fun y j => l (g y) j (a y)) (b:=fun y j => r (g y) j (a y))
    (d.extn e) ((h.extn e).comp (MapT.pair (.fixed _) MapT.idn (MapT.const (a:=a) t.2)))
    ((q.extn e).comp (MapT.pair (.fixed _) MapT.idn (MapT.const (a:=a) t.2)))
  apply (u.use (fun y => (i y).1) t.1).congr
  intro y; change Radix.key _ (Sum.elim _ _ (i y).1) = Radix.key _ (Sum.elim (l (g y)) (r (g y)) (i y).1 (i y).2)
  cases (i y).1 <;> rfl
namespace Wired
lemma next {u : ∀ x,Block (b x) (c x) (m x)} (p : Wired Γ v) (q : Wired Γ u)
    (d : Fit Γ I) (s : Fit Γ J)
    (hn : Fit Γ (fun x => Fin (n x))) (hm : Fit Γ (fun x => Fin (m x))) :
    Wired Γ (fun x => (v x).next (u x)) := by
  let a := fun x (i : Fin (n x)) => (@finSumFinEquiv (n x) (m x)) (.inl i)
  let z := fun x (i : Fin (m x)) => (@finSumFinEquiv (n x) (m x)) (.inr i)
  have ha : MapT Γ a := fun _ _ _ _ _ h => h
  have hz : MapT Γ z := fun _ _ _ e _ h => (e.fast hn.len).add h
  have left := MapT.map d d MapT.idn ha
  have right := MapT.join s (left.comp p.read) ((MapT.right d).comp hz)
  have w := hn.plus hm
  let ll := fun x => Sum.map (@id (I x)) (a x)
  let rr := fun x => Sum.elim (ll x ∘ (v x).read) (Sum.inr ∘ z x)
  have h := MapT.casePair (l:=fun x i => rename (ll x) ((v x).clauses i))
    (r:=fun x i => rename (rr x) ((u x).clauses i)) hn
    (renamed (q:=fun x => (v x).clauses) (d.sum hn) (d.sum w) left p.gate)
    (renamed (q:=fun x => (u x).clauses) (s.sum hm) (d.sum w) right q.gate)
  have step : MapT Γ (fun x => (@finSumFinEquiv (n x) (m x)).symm) :=
    fun _ _ _ _ _ t => t.congr fun _ => (sumAt _).symm
  exact ⟨right.comp q.read,h.comp (MapT.pair (.fixed _) (step.comp (MapT.fst (.fixed _)))
    (MapT.snd (.fixed _)))⟩
lemma join {u : ∀ x,Block (f x) (c x) (m x)} (p : Wired Γ v) (q : Wired Γ u)
    (d : Fit Γ I) (s : Fit Γ J)
    (hn : Fit Γ (fun x => Fin (n x))) (hm : Fit Γ (fun x => Fin (m x))) :
    Wired Γ (fun x => (v x).join (u x)) := by
  unfold Block.join
  apply same; apply post
  · apply next (d:=d) (s:=d.sum s) (hn:=hn) (hm:=hm)
    · exact p.keep d
    · apply keep _ (d.sum s)
      exact inputs q MapT.left d (d.sum s) hm
  · exact MapT.map s (d.sum s) (MapT.right d) MapT.idn
end Wired

end
end PriceTime
