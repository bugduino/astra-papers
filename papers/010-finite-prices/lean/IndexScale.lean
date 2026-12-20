import IndexWork
import Linear10
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}
variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}
open Cert
variable {w : ℕ} {a b : X → ℤ}


def stretch (w : ℕ) := 5 + w*(16+186*w)
def linear (r w : ℕ) := 5 + r*(stretch w+13+93*w)
lemma partial_steps (a : X → ℤ) (w d : ℕ) (z : ℤ) (lo : 0 ≤ z) (hi : z < 2^d) :
    (partialScale a w d z lo hi).steps ≤ 5 + d*(16+186*w) := by
  induction d generalizing z with
  | zero =>
    rw [partialScale]
    simp only [Block.same_steps,Block.pad_steps]
    have := fixed_steps (digits w a) w 0
    omega
  | succ d ih =>
    rw [partialScale]
    have h := ih (z/2) (by omega) (by rw [pow_succ] at hi; omega)
    conv_rhs => rw [Nat.succ_mul]
    split <;> simp only [addAt,Block.same_steps,Block.pad_steps,Block.next_steps,
      Block.input_steps,Block.keep_steps,add_steps] <;> omega

lemma scale_steps (a : X → ℤ) (w : ℕ) (z : ℤ) :
    (mulBy a w z).steps ≤ stretch w := by
  simp only [mulBy,Block.same_steps]
  exact partial_steps _ _ _ _ _ _

lemma sum_steps (f : X → BitVec I) (w m : ℕ) (a : Fin m → X → ℤ) (z : Fin m → ℤ)
    (p : Fin m → Fin w → I) (hp : ∀ j x, f x ∘ p j = digits w (a j) x) :
    (sumFin f w m a z p hp).steps ≤ linear m w := by
  induction m with
  | zero =>
    rw [sumFin]
    simp only [Block.same_steps,Block.pad_steps,linear]
    have := fixed_steps f w 0; omega
  | succ m ih =>
    rw [sumFin]
    have hh := ih (fun i => a i.succ) (fun i => z i.succ) (fun i => p i.succ)
      (fun i => hp i.succ)
    have h := scale_steps (a 0) w (z 0)
    simp only [together,Block.same_steps,Block.pad_steps,Block.next_steps,Block.join_steps,
      Block.input_steps,add_steps]
    unfold linear at *
    conv_rhs => rw [Nat.succ_mul]
    omega

lemma weighted_steps [Fintype J] [Finite.Radix J] (f : X → BitVec I) (w : ℕ)
    (a : J → X → ℤ) (z : J → ℤ) (p : J → Fin w → I)
    (hp : ∀ j x, f x ∘ p j = digits w (a j) x) :
    (weighted f w a z p hp).steps ≤ linear (Fintype.card J) w := by
  simp only [weighted,Block.same_steps]
  exact sum_steps _ _ _ _ _ _ _
#print axioms weighted_steps
end
end Astra.Build
