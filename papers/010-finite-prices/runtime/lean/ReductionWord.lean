import ReductionInput
namespace PriceTime.Extension
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Cubic.index Cubic.canonical
variable {α : Type} {Γ : Ctx α}

variable {A B C : Type} {m L : ℕ}

def symbol (q : Bits L) (i : ℕ) : ℕ :=
  if h : i < L then Radix.key _ (q ⟨i,h⟩) else if i=5*L then 1 else 2
def mask (q : Bits L) : Layout A B C (Fin m) → ℕ
 | .inr (.inr i) => symbol q i.val
 | _ => 2

/-- 0 and 1 prescribe the bit. 2 is a star. -/
def matchesWord {J : Type} (v : V J) (f : J → ℤ) := ∀ j, f j = 2 ∨ v j = (f j : ℝ)
lemma bitReal (b : Bool) : (Radix.key _ b : ℝ) = if b then 1 else 0 := by
  cases b
  · exact Nat.cast_zero
  · exact Nat.cast_one
lemma bitVal (b : Bool) : Radix.key _ b ≤ 1 := by cases b <;> decide

theorem matches_iff (q : Bits L) (h : 5*L+1 ≤ m) (v : V (Layout A B C (Fin m))) :
    matchesWord v (fun j => mask q j) ↔
      v ∘ lockExtra B A C h = word (CNF.lock q) := by
  constructor
  · intro p
    funext j
    cases j with
    | inl i =>
      have u := p (.inr (.inr ⟨i.val,by omega⟩))
      simp only [mask,symbol,dif_pos i.isLt,Fin.eta,Int.cast_natCast] at u
      rw [bitReal] at u
      exact u.resolve_left (by have := bitVal (q i); omega)
    | inr i =>
      have u := p (.inr (.inr ⟨5*L,by omega⟩))
      simp [mask,symbol,show ¬ 5*L < L by omega] at u
      exact u
  · intro p j
    rcases j with i|u|i
    · left; rfl
    · left; rfl
    simp only [mask,symbol,Int.cast_natCast]
    by_cases b : i.val < L
    · rw [dif_pos b,bitReal]
      right
      exact congrFun p (.inl ⟨i.val,b⟩)
    rw [dif_neg b]
    by_cases e : i.val = 5*L
    · right
      rw [if_pos e,Nat.cast_one,show i = ⟨5*L,by omega⟩ from Fin.ext e]
      exact congrFun p (.inr 0)
    · left; rw [if_neg e]; rfl

theorem trit (q : Bits L) (j : Layout A B C (Fin m)) : mask q j ≤ 2 := by
  rcases j with i|u|i
  · exact le_rfl
  · exact le_rfl
  simp only [mask,symbol]
  split
  · exact (bitVal _).trans (by decide)
  · split <;> decide
end
end PriceTime.Extension
