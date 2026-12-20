import SeedLength
namespace Astra.Finite
noncomputable section
open Classical Finset
variable {I J : Type} {n m : ℕ}

class Radix (X : Type) where
  size : ℕ
  code : X ≃ Fin size

namespace Radix
instance fin (n : ℕ) : Radix (Fin n) := ⟨n,Equiv.refl _⟩
instance bit : Radix Bool := ⟨2,finTwoEquiv.symm⟩
instance two : Radix (ZMod 2) := ⟨2,Equiv.refl _⟩

def prod' (a : Radix I) (b : Radix J) : Radix (I × J) :=
  ⟨a.size*b.size,(Equiv.prodCongr a.code b.code).trans finProdFinEquiv⟩

def vector : (n : ℕ) → (B : Fin n → Type) → (∀ i, Radix (B i)) → Radix (∀ i, B i)
  | 0, B, _ => ⟨1,Equiv.ofUnique _ _⟩
  | n+1, B, data =>
    let r := prod' (data 0) (vector n (fun i => B i.succ) (fun i => data i.succ))
    ⟨r.size,(Fin.consEquiv B).symm.trans r.code⟩

variable [a : Radix I] [b : Radix J]
instance prod : Radix (I × J) := prod' a b
instance sum : Radix (I ⊕ J) :=
  ⟨a.size+b.size,(Equiv.sumCongr a.code b.code).trans finSumFinEquiv⟩

instance arr : Radix (I → J) :=
  let v := vector a.size (fun _ => J) (fun _ => b)
  ⟨v.size,(Equiv.arrowCongr a.code (Equiv.refl J)).trans v.code⟩

instance amps (t d : ℕ) : Radix (Amps t d) :=
  vector d (fun i => Fin (level t i)) (fun _ => fin _)


variable [Fintype I] [Fintype J]

def enum (I : Type) [a : Radix I] [Fintype I] : I ≃ Fin (Fintype.card I) :=
  a.code.trans (finCongr ((Fintype.card_fin _).symm.trans (Fintype.card_congr a.code).symm))

def numbering (h : Fintype.card I = n) : I ≃ Fin n := (enum I).trans (finCongr h)

def inject (h : Fintype.card I ≤ Fintype.card J) : I ↪ J where
  toFun x := (enum J).symm (Fin.castLE h (enum I x))
  inj' := by
    intro x y he
    have hx := congrArg Fin.val ((enum J).symm.injective he)
    exact (enum I).injective (Fin.ext hx)

def key (I : Type) [a : Radix I] (x : I) := (a.code x).val
lemma inj (I : Type) [a : Radix I] : Function.Injective (key I) :=
  Fin.val_injective.comp a.code.injective

set_option synthInstance.maxSize 8192
def cubicOrder (i N B : ℕ) : Order (Cubic.Trials i N B) := (enum _).symm
def packedOrder (i o l B : ℕ) : Order (Packed.Seeds i o l B) := (enum _).symm
#print axioms cubicOrder
#print axioms packedOrder
end Radix
end
end Astra.Finite
