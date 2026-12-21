import MaskClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {l k h a n : α → ℕ}
open Astra.Cert Astra.Cert.Ternary

attribute [local instance] masks
def ternaryDigit {d : ℕ} (S : Finset (Fin d)) (u : ℕ) (j : Fin d) :=
  u / 3^(S.card - (indexAt Fin.val S j + 1)) % 3
def seq3 {d : ℕ} (S : Finset (Fin d)) (v : ↥S → Fin 3) : ℕ :=
  letI : Radix ↥S := byKey Fin.val Fin.val_injective S
  Radix.key _ v
lemma readThree {d : ℕ} (S : Finset (Fin d)) (v : ↥S → Fin 3) (j : Fin d) (hj : j ∈ S) :
    ternaryDigit S (seq3 S v) j = (v ⟨j,hj⟩).val := by
  letI : Radix ↥S := byKey Fin.val Fin.val_injective S
  exact atKey v ⟨j,hj⟩

structure Placed {l k a h : ℕ} (p : Ternary.Packing l k a (2*h)) : Prop where
  mem : ∀ i, p.S i ∈ (univ : Finset (Fin (2*h))).powersetCard h
  rank : ∀ i, indexAt bitKey ((univ : Finset (Fin (2*h))).powersetCard h) (p.S i) = i.val
  row : ∀ i x, seq3 (p.S i) (p.u i x) = x.val
  col : ∀ i y, seq3 (p.S i)ᶜ (p.v i y) = y.val

lemma placedOrder {l k a h : ℕ} (hh : Fintype.card (Fin l) ≤ (2*h).choose h)
    (hj : Fintype.card (Fin (2*k)) ≤ 3^h) (hk : Fintype.card (Fin a) ≤ 3^h) :
    Placed (orderPack hh hj hk) := by
  let E := (univ : Finset (Fin (2*h))).powersetCard h
  letI : Radix ↥E := byKey bitKey (bitKey_inj _) E
  let f : Fin l ↪ E := Radix.inject (by simpa [E,card_powersetCard] using hh)
  let S := fun u => (f u).val
  have hs (u) : (S u).card = h := (mem_powersetCard.mp (f u).property).2
  have hc (u) : ((S u)ᶜ).card = h := by rw [card_compl,hs,Fintype.card_fin]; omega
  constructor
  · exact fun i => (f i).property
  · intro i
    exact keyInject (J:=↥E) (by simpa [E,card_powersetCard] using hh) i
  · intro i x
    letI : Radix ↥(S i) := byKey Fin.val Fin.val_injective (S i)
    exact keyInject (J:=↥(S i) → Fin 3) (by simpa [Fintype.card_fun,hs] using hj) x
  · intro i y
    letI : Radix ↥((S i)ᶜ) := byKey Fin.val Fin.val_injective (S i)ᶜ
    exact keyInject (J:=↥((S i)ᶜ) → Fin 3)
      (by simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hc] using hk) y

lemma Placed.read {l k a h : ℕ} {p : Ternary.Packing l k a (2*h)} (v : Placed p)
    (i : Fin l) (x : Fin (2*k)) (y : Fin a) (j : Fin (2*h)) :
    (if j ∈ p.S i then ternaryDigit (p.S i) x.val j else ternaryDigit (p.S i)ᶜ y.val j) =
    (p.slot i (x,y) j).val := by
  unfold Ternary.Pack.slot Ternary.address
  by_cases e : j ∈ p.S i
  · rw [if_pos e,dif_pos e,←v.row i x]; exact readThree _ _ _ e
  · rw [if_neg e,dif_neg e,←v.col i y]; exact readThree _ _ _ (mem_compl.mpr e)

end
end PriceTime
