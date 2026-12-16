import SourceClock

/-! Conversion from a unary counter to a fixed-width binary field,
least significant bit first. The writer prepends to an existing tail.
The decoder returns the unconsumed portion exactly. -/
namespace Hazard.Build.Direct.Flat.Format

abbrev Stream := List Bool

def half : ℕ → (ℕ × Bool) × ℕ
  | 0 => ((0,false),1)
  | 1 => ((0,true),2)
  | n+2 =>
    let t := half n
    ((t.1.1+1,t.1.2),t.2+3)

theorem half_spec (n : ℕ) :
    (half n).1.1*2 + (half n).1.2.toNat = n ∧ (half n).2 ≤ 2*n+1 := by
  induction n using half.induct with
  | case1 => decide
  | case2 => decide
  | case3 n ih =>
    rw [half]
    simp only
    omega

def send : ℕ → ℕ → Stream → Stream × ℕ
  | 0,_,s => (s,1)
  | w+1,n,s =>
    let h := half n
    let r := send w h.1.1 s
    (h.1.2 :: r.1,h.2+r.2+1)

def read : ℕ → Stream → ℕ × Stream
  | 0,s => (0,s)
  | _+1,[] => (0,[])
  | w+1,b::s =>
    let r := read w s
    (r.1*2+b.toNat,r.2)

def digitCost (w n : ℕ) := w*(2*n+2)+1

theorem send_size (w n : ℕ) (s : Stream) :
    (send w n s).1.length = w + s.length ∧ (send w n s).2 ≤ digitCost w n := by
  induction w generalizing n with
  | zero => simp [send,digitCost]
  | succ w ih =>
    obtain ⟨len,le⟩ := ih (half n).1.1
    obtain ⟨eq,h⟩ := half_spec n
    have H := Nat.mul_le_mul_left w (show 2*(half n).1.1+2 ≤ 2*n+2 by omega)
    simp only [send,List.length_cons,digitCost,Nat.succ_mul] at *
    constructor <;> omega

theorem received (w n : ℕ) (s : Stream) (h : n < 2^w) :
    read w (send w n s).1 = (n,s) := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simp at h; omega
    subst n
    rfl
  | succ w ih =>
    have eq := (half_spec n).1
    rw [pow_succ] at h
    rw [send,read]
    simp only [ih _ (by omega : (half n).1.1 < 2^w),eq]

#guard (send 4 11 [true]).1 == [true,true,false,true,true]
#guard read 4 (send 4 11 [true]).1 == (11,[true])
#print axioms received

end Hazard.Build.Direct.Flat.Format
