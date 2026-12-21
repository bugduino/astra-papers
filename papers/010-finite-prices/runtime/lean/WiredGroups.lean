import WiredTable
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

variable [∀ x,Fintype (I x)] [∀ x,Fintype (J x)]
theorem wiredCount (d : Domain Γ I) {S : ∀ x,Finset (I x)}
    (v : LiveSet Γ S) (h : ∀ x,(S x).card ≤ 16384) :
    Wired Γ (fun x => counted (S x) (h x)) := by
  letI : ∀ x, Radix ↥(S x) := fun x => byKey (Radix.key _) (Radix.inj _) (S x)
  let r : Fit Γ (fun x => ↥(S x)) :=
    ⟨v.count d,(Small.num 16384).mono h⟩
  let w := Fit.fixed (Γ:=Γ) (Fin 15)
  let b := sumFit w (fitCard r)
  unfold counted
  apply Wired.same
  apply Wired.weaken _ d.fit (w.plus b) (.fixed _)
  apply Wired.next _ _ d.fit (d.fit.sum w) w b
  · exact (Wired.zero d.fit w).keep d.fit
  · apply weightedTime (d.fit.sum w) w r
    · intro β Δ g e i k; exact scFix
    · intro β Δ g e i k
      have m := (v.extend e).inverse (d.extend e) (fun y => (i y).val)
        (fun y => (i y).property) k
      exact zeroPort ((d.extend e).fit) (w.extn e) (i:=fun y => (i y).val) m

lemma groupsFit (d : Fit Γ J) :
    FinT Γ (fun x => Fintype.card (J x)*groupCost) :=
  (fitCard d).times (.fixed _)
theorem wiredGroups (d : Domain Γ I) (s : Fit Γ J)
    {G : ∀ x,Groups (I x) (J x)} (v : RowTime Γ (fun x => groupInts (G x)))
    (h : ∀ x j,(G x j).card ≤ 16384) :
    Wired Γ (fun x => Build.groups (G x) (h x)) := by
  unfold Build.groups
  apply Wired.batch d.fit (.fixed _) s (.fixed _)
  intro β Δ g e j k
  apply wiredCount (d.extend e)
  intro γ Ξ r b i a
  apply ((v (e.comp b) (fun y => j (r y)) (b.fast k) i a).eq (.num 1)).iff
  intro y; simp [groupInts]

omit [∀ x,Fintype (I x)] [∀ x,Fintype (J x)] in
lemma wiredPair {d : ∀ x, Build.BitVec (I x) → Build.BitVec (J x)}
    {s : ∀ x, Build.BitVec (K x) → Build.BitVec (L x)}
    {v : ∀ x,Block id (d x) (n x)} {u : ∀ x,Block id (s x) (m x)}
    (p : Wired Γ v) (q : Wired Γ u) (hi : Fit Γ I) (hj : Fit Γ J) (hk : Fit Γ K)
    (hn : FinT Γ n) (hm : FinT Γ m) :
    Wired Γ (fun x => pairBlock (v x) (u x)) := by
  unfold pairBlock
  apply Wired.join _ _ (hi.sum hk) hj hn hm
  · apply Wired.inputs _ MapT.left hi (hi.sum hk) hn
    exact ⟨p.read,p.gate⟩
  · apply Wired.inputs _ (MapT.right hi) hk (hi.sum hk) hm
    exact ⟨q.read,q.gate⟩

end
end PriceTime
