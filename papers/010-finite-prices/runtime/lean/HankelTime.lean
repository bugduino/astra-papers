import EncodeTime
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

def NatRead (Γ : Ctx α) {U : α → Type} [∀ x,Radix (U x)] (p : ∀ x,U x → ℕ) :=
  ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y, U (g y),
    KeyT Δ i → Fast Δ (fun y => p (g y) (i y))
theorem hankelTime [∀ x,Fintype (J x)] [∀ x,Fintype (I x)] (d : Fit Γ I) (u : FinT Γ w) (t : FinT Γ n)
    (s : Small Γ (fun x => 512^(n x))) {H : α → ℕ → ℤ}
    (c : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i, Fast Δ i →
      Signed Δ (fun y => H (g y) (i y)))
    {p : ∀ x,I x → ℕ} {q : ∀ x,J x → ℕ}
    (l : NatRead Γ p) (z : NatRead Γ q)
    (hp : ∀ x,Function.Injective (p x))
    (h : ∀ x i, p x i < 256^n x) (g' : ∀ x j, q x j < 256^n x)
    (f : ∀ x,I x → X x → ℤ) :
    Wired Γ (fun x => hankel (w x) (g:=256) (by decide) (H x)
      (p x) (q x) (hp x) (h x) (g' x) (f x)) := by
  unfold hankel
  apply encodedTime d t u s _ _ _ _ (splitTime (by decide) t p h l)
    (splitTime (by decide) t q g' z) _ _ _ _ (by simp) (by decide)
  intro β Δ r e i k
  apply c e
  have sm := (e.small s).mono (b:=fun y => 256^(n (r y)))
    (fun _ => Nat.pow_le_pow_left (by decide) _)
  exact (radixTime (g:=256) (t.extn e) (v:=i) k sm).val

lemma lineAt {c : ∀ x, Line (k x) (t x) (b x)}
    (z : FinT Γ (fun x => b x*(2*k x)+t x)) (h : NatRead Γ (fun x j => (c x j).val))
    {i : α → ℕ} (p : Fast Γ i) : Fast Γ (fun x => readLine (c x) (i x)) := by
  apply (p.lt z.val).branch
  · have e := Ext.only Γ (fun x => i x < b x*(2*k x)+t x)
    apply (h e (fun x => ⟨_,x.property⟩) (e.fast p)).congr
    intro x; unfold readLine; rw [dif_pos x.property]
  · apply (Fast.num 0).congr
    intro x; unfold readLine; rw [dif_neg x.property]

lemma rankTime (d : FinT Γ k) :
    NatRead Γ (fun x (i : Fin (b x) × Fin (2*k x)) => Cert.rankIx i) := by
  intro β Δ r e i h
  let t := (Fast.num 2).mul (e.fast d.val)
  have p := Fast.parts (v:=i) h t
  exact (p.1.mul t).add p.2
lemma zeroPort (d : Fit Γ I) (_u : FinT Γ w) {i : ∀ x,I x} (h : KeyT Γ i) :
    MapT Γ (fun x (j : Fin (w x)) => if j.val = 0 then
      (Sum.inl (i x) : I x ⊕ Fin (w x)) else .inr j) := by
  intro β Δ g e j k
  have a := (MapT.left (I:=I) (J:=fun x => Fin (w x))).use i h
  have b := MapT.right (J:=fun x => Fin (w x)) d e j k
  apply ((k.eq (.num 0)).select (e.fast a) b).congr
  intro y; dsimp only
  split
  · rename_i h; rw [if_pos (show (j y).val = 0 from h)]
  · rename_i h; rw [if_neg (show (j y).val ≠ 0 from h)]
lemma asNumTime (d : Fit Γ I) (u : FinT Γ w) {i : ∀ x,I x} (h : KeyT Γ i) :
    Wired Γ (fun x => asNum (f x) (i x) (w x)) := by
  unfold asNum
  apply Wired.same
  exact ((Wired.zero d u).keep d).post (zeroPort d u h)

end
end PriceTime
