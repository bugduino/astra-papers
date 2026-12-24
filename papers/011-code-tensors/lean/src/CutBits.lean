import CutRank
import Mathlib.Analysis.SpecialFunctions.Log.Basic
noncomputable section
namespace Candidate.ATG
open Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)] (H : AddSubgroup (∀ i, A i))

abbrev Slots (A : I → Type) (S : Finset I) := (i : S) → A i.val

def read (S : Finset I) : H →+ Slots A S where
  toFun x i := x.val i.val
  map_zero' := rfl
  map_add' _ _ := rfl

omit [∀ i, Fintype (A i)] in
theorem joint_read (S : Finset I) : Joint (read H S) (read H Sᶜ) := by
  intro x y he hf
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ S
  · exact congrFun he ⟨i,hi⟩
  exact congrFun hf ⟨i,mem_compl.mpr hi⟩

def imageSize {U V : Type} [Fintype U] (f : U → V) := (univ.image f).card

theorem image_eq {U V : Type} [Fintype U] [DecidableEq V] (f : U → V) :
    imageSize f = (univ.image f).card := by
  unfold imageSize
  congr 2; exact Subsingleton.elim _ _

theorem rank_sizes {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [AddCommGroup Z] [AddCommGroup X] [AddCommGroup Y]
    (l : Z →+ X) (r : Z →+ Y) (K : Type) [Field K] (a : X) (b : Y) (h : Joint l r) :
    (cut l r K a b).rank * Fintype.card Z = imageSize l * imageSize r :=
  rank_formula l r K a b h

def size (S : Finset I) := imageSize (read H S)

def bits (n : ℕ) := Real.log n / Real.log 2

def entropy (S : Finset I) := bits (size H S)

theorem bits_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    bits (m*n) = bits m + bits n := by
  rw [bits,bits,bits,Nat.cast_mul,Real.log_mul (by positivity) (by positivity), add_div]

theorem size_pos (S : Finset I) : 0 < size H S :=
  by rw [size,image_eq]; exact card_pos.mpr (univ_nonempty.image (read H S))

theorem empty : entropy H ∅ = 0 := by
  have E : (univ.image (read H ∅)) = {read H ∅ 0} := by
    ext x
    rw [mem_image,mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun hx => ⟨0,mem_univ _,hx.symm⟩⟩
  rw [entropy,size,image_eq,E]; simp [bits]

theorem total : entropy H univ = bits (Fintype.card H) := by
  have J : Function.Injective (read H univ) := by
    intro x y he
    exact Subtype.ext (funext fun i => congrFun he ⟨i,mem_univ i⟩)
  rw [entropy,size,image_eq,card_image_of_injective _ J,card_univ]

def flatten (K : Type) [Field K] (a : ∀ i, A i) (S : Finset I) :=
  cut (read H S) (read H Sᶜ) K (fun i => a i.val) (fun i => a i.val)

theorem log_rank (K : Type) [Field K] (a : ∀ i, A i) (S : Finset I) :
    bits (flatten H K a S).rank = entropy H S + entropy H Sᶜ - entropy H univ := by
  have E : (flatten H K a S).rank * Fintype.card H = size H S * size H Sᶜ :=
    rank_sizes (read H S) (read H Sᶜ) K (fun i => a i.val) (fun i => a i.val) (joint_read H S)
  have he : 0 < (flatten H K a S).rank := Nat.pos_of_mul_pos_right
    (show 0 < (flatten H K a S).rank * Fintype.card H by rw [E]; exact Nat.mul_pos (size_pos H S) (size_pos H Sᶜ))
  rw [total,eq_sub_iff_add_eq,← bits_mul he Fintype.card_pos,E,
    bits_mul (size_pos H S) (size_pos H Sᶜ)];rfl
end Candidate.ATG
