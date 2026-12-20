import Adder10
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}
variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}
open Cert
variable {w : ℕ} {a b : X → ℤ}


namespace Block
@[simp] lemma same_steps (v : Block f g n) {a : X → BitVec I} {b : X → BitVec J}
    (i : ∀ x, a x = f x) (o : ∀ x, g x = b x) : (v.same i o).steps = v.steps := rfl
@[simp] lemma post_steps (v : Block f g n) (p : K → J) :
    (v.post p).steps = v.steps+1 := rfl
@[simp] lemma input_steps (v : Block f g n) (u : X → BitVec K) (p : I → K) (eq : ∀ x, u x ∘ p = f x) :
    (v.inputs u p eq).steps = v.steps+1 := rfl
@[simp] lemma keep_steps (v : Block f g n) : v.keep.steps = v.steps+1 := rfl
@[simp] lemma pad_steps (v : Block f g n) (le : n ≤ m) : (v.weaken le).steps = v.steps+1 := rfl
@[simp] lemma next_steps (v : Block f g n) (u : Block g h m) :
    (v.next u).steps = v.steps+u.steps+1 := rfl
@[simp] lemma join_steps (v : Block f g n) (u : Block f h m) :
    (v.join u).steps = v.steps+u.steps+5 := by
  simp only [join,same_steps,post_steps,next_steps,keep_steps,input_steps]; omega
lemma batch_steps [Fintype L] (e : L ≃ Fin (Fintype.card L)) {v : L → X → BitVec J}
    (bs : ∀ l, Block f (v l) n) {k : ℕ} (h : ∀ j, (bs j).steps ≤ k) :
    (batch e bs).steps ≤ k+1 :=
  Nat.succ_le_succ (Finset.sup_le_iff.mpr (fun i _ => h i))
end Block

lemma fixed_steps (f : X → BitVec I) (w : ℕ) (z : ℤ) : (fixed f w z).steps ≤ 4 := by
  simp only [fixed,Block.pad_steps,Block.post_steps]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Block.batch_steps _ _ (k:=1) (fun _ => le_rfl)))

@[simp] lemma triple_steps (f : X → BitVec I) (i j k : I) (op : Bool → Bool → Bool → Bool) :
    (triple f i j k op).steps = 41 := rfl

@[simp] lemma adc_steps (w : ℕ) (a b : X → ℤ) (c : X → Bool) :
    (adc w a b c).steps = 1+93*w := by
  induction w generalizing a b c with
  | zero => rfl
  | succ w ih =>
    rw [adc]
    simp only [Block.same_steps,Block.pad_steps,Block.post_steps,Block.next_steps,Block.keep_steps,
      Block.join_steps,Block.input_steps,triple_steps,ih]
    omega

@[simp] lemma add_steps (w : ℕ) (a b : X → ℤ) : (add w a b).steps = 5+93*w := by
  have hc (X I : Type) (f : X → BitVec I) (x) : (constant f x).steps = 1 := rfl
  simp only [add,Block.same_steps,Block.keep_steps,Block.input_steps,Block.next_steps,adc_steps,hc]
  omega

#print axioms add_steps
end
end Astra.Build
