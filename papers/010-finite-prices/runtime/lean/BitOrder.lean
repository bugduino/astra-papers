import PaperCosts
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

open Astra Astra.Finite
noncomputable section
open Classical
variable {I : Type} [Radix I] {n : ℕ}

lemma pad_at (x k j : ℕ) (h : j < k) :
    (pad k x)[j]? = some (decide ((x / 2^j) % 2 = 1)) := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [pad]
    | succ j =>
      rw [pad,List.getElem?_cons_succ,ih _ j (by omega),Nat.div_div_eq_div_mul,pow_succ']

/-- Tape cell zero represents the final coordinate in radix order. -/
theorem inputOrder (w : I → Bool) (i : I) (h : Radix.size I = n) :
    (pad n (Radix.key _ w))[n-(Radix.key _ i + 1)]? = some (w i) := by
  subst n
  have b : Radix.key I i < Radix.size I := (Radix.code i).isLt
  have r := atKey w i
  rw [boolSize] at r
  rw [pad_at _ _ _ (by omega),r]
  cases w i <;> rfl

/-- At each admitted length all bit tapes represent words, uniquely. -/
theorem inputAll (I : Type) [Radix I] (h : Radix.size I = n)
    (tape : Word) (ht : tape.length = n) :
    ∃! w : I → Bool, pad n (Radix.key _ w) = tape := by
  have e : Radix.size (I → Bool) = 2^n := by rw [arrSize,boolSize,h]
  let a : Fin (Radix.size (I → Bool)) := ⟨value tape,by rw [e,←ht]; exact val_small _⟩
  let w := ((inferInstance : Radix (I → Bool)).code).symm a
  have p : Radix.key _ w = value tape := congrArg Fin.val (Equiv.apply_symm_apply _ a)
  refine ⟨w,by dsimp only; rw [p,←ht,pad_read],?_⟩
  intro u q
  apply Radix.inj
  have b : Radix.key _ u < Radix.size (I → Bool) := (Radix.code u).isLt
  rw [e] at b
  rw [p,←q, read_pad _ _ b]

/-- A witness in the polynomial grammar also yields a conventional
    bound by a constant times one fixed power of the input length plus one. -/
theorem exponent {p : ℕ → ℕ} (a : Poly p) : ∃ c d : ℕ, ∀ n, p n ≤ c*(n+1)^d := by
  induction a with
  | num k => exact ⟨k,0,by simp⟩
  | var => exact ⟨1,1,by simp⟩
  | sum _ _ ih ig =>
    obtain ⟨c,d,u⟩ := ih
    obtain ⟨e,f,v⟩ := ig
    refine ⟨c+e,d+f,fun n => ?_⟩
    rw [add_mul]
    exact Nat.add_le_add
      ((u n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (by omega))))
      ((v n).trans (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by omega) (by omega))))
  | mul _ _ ih ig =>
    obtain ⟨c,d,u⟩ := ih
    obtain ⟨e,f,v⟩ := ig
    refine ⟨c*e,d+f,fun n => ?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul (u n) (v n)
#print axioms inputOrder
#print axioms inputAll
#print axioms exponent
end
end PriceTime.Binary
