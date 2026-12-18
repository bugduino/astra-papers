import Counting
namespace Astra
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool

def readBits : {n : ℕ} → Bits n → ℕ
  | 0, _ => 0
  | _+1, x => 2 * readBits (fun i => x i.succ) + (if x 0 then 1 else 0)

def bits (n a : ℕ) : Bits n := fun i => a.testBit i.val

lemma readBits_bits {n a : ℕ} (h : a < 2^n) : readBits (bits n a) = a := by
  induction n generalizing a with
  | zero =>
    simp at h
    simp [readBits,h]
  | succ n ih =>
    rw [pow_succ] at h
    have hh : (fun i : Fin n => bits (n+1) a i.succ) = bits n (a/2) := by
      ext i
      simp [bits,Nat.testBit_succ]
    rw [readBits,hh,ih (by omega)]
    have he := Nat.div_add_mod a 2
    rcases Nat.mod_two_eq_zero_or_one a with h0|h1
    · simp [bits,Nat.testBit_zero,h0]; omega
    · simp [bits,Nat.testBit_zero,h1]; omega

structure Packet (A : Type) (n : ℕ) where
  put : A → Bits n
  get : Bits n → A
  law : Function.LeftInverse get put

namespace Packet
variable {A B I : Type} {n m t : ℕ}

def field (hp : 0 < m) (h : m ≤ 2^n) : Packet (Fin m) n where
  put i := bits n i.val
  get x := ⟨readBits x % m,Nat.mod_lt _ hp⟩
  law i := Fin.ext (by
    change readBits (bits n i.val) % m = i.val
    rw [readBits_bits (i.isLt.trans_le h),Nat.mod_eq_of_lt i.isLt])

def fixed (n : ℕ) := field (m:=2^n) (by positivity) le_rfl

def pair (p : Packet A n) (q : Packet B m) : Packet (A × B) (n+m) where
  put v := Sum.elim (p.put v.1) (q.put v.2) ∘ finSumFinEquiv.symm
  get x := (p.get (fun i => x (finSumFinEquiv (.inl i))),
            q.get (fun j => x (finSumFinEquiv (.inr j))))
  law := by
    rintro ⟨x,y⟩
    simp [Function.comp_def,p.law x,q.law y]

def array (p : Packet A n) (e : I ≃ Fin t) : Packet (I → A) (t*n) where
  put y := fun j => p.put (y (e.symm (finProdFinEquiv.symm j).1)) (finProdFinEquiv.symm j).2
  get x := fun i => p.get (fun j => x (finProdFinEquiv (e i,j)))
  law := by
    intro x
    funext i
    simp [p.law (x i)]

def many (p : Packet A n) (t : ℕ) : Packet (Fin t → A) (t*n) := p.array (Equiv.refl _)

theorem injective (p : Packet A n) : Function.Injective p.put := p.law.injective

end Packet
#print axioms Packet.pair
#print axioms Packet.array
#print axioms Packet.field
end
end Astra
