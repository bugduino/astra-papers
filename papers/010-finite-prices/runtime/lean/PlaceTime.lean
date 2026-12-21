import FoldTime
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

lemma locTime {S : ∀ x, Finset (Fin (n x))} (v : LiveSet Γ S)
    (d : Domain Γ (fun x => Fin (n x))) {u : ∀ x,↥(S x) → Fin 3}
    (m : Fast Γ (fun x => seq3 (S x) (u x))) :
    KeyT Γ (fun x => loc (S x) (u x)) := by
  apply d.tabulate _ (.num _)
  intro β Δ g e i k
  let z := fun y => ternaryDigit (S (g y)) (seq3 (S (g y)) (u (g y))) (i y)
  let r := fun y => (⟨z y, Nat.mod_lt _ (by decide : 0 < 3)⟩ : Fin 3)
  have f : KeyT Δ r := digitTime (v.extend e) (d.extend e) (e.fast m) i k
  apply ((v e i k).select (fixedMap (some : Fin 3 → Sym) (a:=r) f)
    (.num (Radix.key Sym none))).congr
  intro y
  by_cases a : i y ∈ S (g y)
  · have eq : r y = u (g y) ⟨i y,a⟩ := Fin.ext (readThree ..)
    simp only [loc,eq,a,if_true,dif_pos]
  · simp [loc,a]

lemma srcTime (ok : ∀ x, Placed (p x)) (d : Domain Γ (fun x => Fin (2*h x)))
    (s : Small Γ (fun x => 2^(2*h x))) (f : Fast Γ h) (hk : FinT Γ k) :
    MapT Γ (fun x => (p x).src) := by
  intro β Δ g e i t
  have b := Fast.parts (v:=i) t ((Fast.num 2).mul (e.fast hk.val))
  let r := fun y => (i y).1
  let m := masksTime (fun y => p (g y)) (fun y => ok _) r b.1 (d.extend e) (e.small s) (e.fast f)
  apply locTime (S:=fun y => (p (g y)).S (r y)) m (d.extend e)
  exact b.2.congr fun y => ((ok _).row ..).symm
lemma dstTime (ok : ∀ x, Placed (p x)) (d : Domain Γ (fun x => Fin (2*h x)))
    (s : Small Γ (fun x => 2^(2*h x))) (f : Fast Γ h) (ha : FinT Γ a) :
    MapT Γ (fun x => (p x).dst) := by
  intro β Δ g e i t
  have b := Fast.parts (v:=i) t (e.fast ha.val)
  let r := fun y => (i y).1
  let m := masksTime (fun y => p (g y)) (fun y => ok _) r b.1 (d.extend e) (e.small s) (e.fast f)
  have o : LiveSet Δ (fun y => ((p (g y)).S (r y))ᶜ) := by
    intro γ Ξ r z j u
    exact (m z j u).not.iff fun _ => mem_compl.symm
  apply locTime o (d.extend e)
  exact b.2.congr fun y => ((ok _).col ..).symm

lemma fourSize (s : Small Γ (fun x => 2^n x)) : Small Γ (fun x => 4^n x) :=
  (s.pow 2).mono fun x => by
    rw [←pow_mul,mul_comm (n x),pow_mul]; exact le_rfl

theorem packedTime (hl : FinT Γ l) (hk : FinT Γ k) (ha : FinT Γ a)
    (ok : ∀ x, Placed (p x)) (d : Domain Γ (fun x => Fin (2*h x)))
    (s : Small Γ (fun x => 2^(2*h x))) (m : Fast Γ h) (t : FinT Γ w)
    {H : ∀ x,Address (2*h x) → ℤ} (q : Coeff Γ H)
    (v : ∀ x, Fin (l x) × Fin (2*k x) → X x → ℤ) :
    Wired Γ (fun x => packed (p x) (H x) (v x) (w x)) := by
  let D := hl.prod ((Fit.fixed (Fin 2)).times hk)
  unfold packed
  apply Wired.same
  exact encodedTime D d.fit t (fourSize s) leaf (fun y i => leaf i y) coeff q
    (srcTime ok d s m hk) (dstTime ok d s m ha) _ _ _ _ (by simp) (by decide) _ _ v

end
end PriceTime
