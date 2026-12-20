import OrderRoutes
import OrderChirp
namespace Astra.Finite
noncomputable section
open Classical Finset Cert

def byKey {X : Type} [Fintype X] (key : X → ℕ) (hinj : Function.Injective key)
    (S : Finset X) : Radix ↥S :=
  let v := ordinal key hinj S
  ⟨S.card, Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨v.injective,by simp⟩)⟩

def bitKey {n : ℕ} (S : Finset (Fin n)) := Radix.key (Fin n → Bool) (fun i => decide (i ∈ S))
lemma bitKey_inj (n : ℕ) : Function.Injective (bitKey (n:=n)) := by
  intro S T he
  have hh := Radix.inj (Fin n → Bool) he
  ext i
  simpa using congrFun hh i

def orderPack {h l k a : ℕ} (hh : Fintype.card (Fin l) ≤ (2*h).choose h)
    (hj : Fintype.card (Fin (2*k)) ≤ 3^h) (hk : Fintype.card (Fin a) ≤ 3^h) :
    Ternary.Packing l k a (2*h) := by
  let E := (univ : Finset (Fin (2*h))).powersetCard h
  letI : Radix ↥E := byKey bitKey (bitKey_inj _) E
  let f : Fin l ↪ E := Radix.inject (by simpa [E,card_powersetCard] using hh)
  let S := fun u => (f u).val
  have hs (u) : (S u).card = h := (mem_powersetCard.mp (f u).property).2
  have hc (u) : ((S u)ᶜ).card = h := by rw [card_compl,hs,Fintype.card_fin]; omega
  refine ⟨S,Subtype.val_injective.comp f.injective,fun a b => (hs a).trans (hs b).symm,?_,?_⟩
  · intro u
    letI : Radix ↥(S u) := byKey Fin.val Fin.val_injective (S u)
    exact Radix.inject (by simpa [Fintype.card_fun,hs] using hj)
  · intro u
    letI : Radix ↥((S u)ᶜ) := byKey Fin.val Fin.val_injective (S u)ᶜ
    exact Radix.inject (by simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,hc] using hk)

namespace Packed
open Bank
variable {i : ℕ}
def packingBy (hi : 2^100 ≤ i) : Ternary.Packing (Q i) (K i) (A i) (2*j i) := by
  apply orderPack
  · rw [Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2^14*i)) (many hi)
  · have he := Nat.pow_le_pow_left (CNF.width_ok i).le 4
    rw [Fintype.card_fin,j,add_assoc,pow_add,← n,mul_comm (n i),K,←mul_assoc]
    apply Nat.mul_le_mul_right
    rw [pow_add]
    refine Nat.mul_le_mul (by decide) (he.trans ?_)
    rw [←pow_mul,mul_comm]
    exact Nat.pow_le_pow_left (by decide) _
  · rw [Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
      (pow_pos (by omega : 0 < i) 3))) (Bank.slots hi)
end Packed

variable {m q h l d e z j y t k R b a g ell u w r : ℕ}
def Factory.matrices (s : Factory m q h l d e z j y t k R b a g ell u w r) : LinesAt k t b :=
  orderedLines s.kp (by have := s.scale; omega)
    ((Nat.le_mul_of_pos_right b s.ap).trans s.ba) s.kt s.scale

set_option synthInstance.maxSize 8192
def Cubic.canonical (i : ℕ) : Cubic.Setup i :=
  let s := Cubic.scale i
  let ht : 0 < Cubic.t i := by have := s.scale; omega
  ⟨Radix.inject (by rw [report_size,Fintype.card_fin]; exact Cubic.header i),
   Radix.numbering ((Fixed.whole i).trans (Cubic.card i)),
   publicRoutes ht s.slots s.pad,public_valid ht s.slots s.pad,
   s.matrices.c,s.matrices.d,s.matrices.ok⟩

def Packed.canonical {i : ℕ} (hi : 2^100 ≤ i) : Packed.Setup i :=
  let s := Packed.scale hi
  let ht : 0 < Packed.U i := by have := s.scale; omega
  ⟨hi,Radix.numbering (Fixed.whole _),Packed.packingBy hi,
   publicRoutes ht s.slots s.pad,public_valid ht s.slots s.pad,
   s.matrices.c,s.matrices.d,s.matrices.ok⟩

#print axioms Cubic.canonical
#print axioms Packed.canonical
end
end Astra.Finite
