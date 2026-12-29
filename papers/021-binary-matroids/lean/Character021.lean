import Walsh021
import Toggle021
noncomputable section
namespace StrictRank
open Finset Matrix
open scoped Classical symmDiff Matrix

variable {E B I : Type} [Fintype E] [Fintype B] [DecidableEq E] [DecidableEq I]

def edge (test : I → E → Bit) (T : Finset I) : Finset E :=
  univ.filter fun e => (∑ i ∈ T, test i e) ≠ 0

def check (test : I → E → Bit) (tw : I → Word E B → Bit) (i : I)
    (x y : Word E B) : Bit := tw i y + ∑ e, test i e * dotB (x e) (y e)

def chars (test : I → E → Bit) (tw : I → Word E B → Bit) (T : Finset I) :
    Matrix (Word E B) (Word E B) ℝ :=
  Matrix.of fun x y => signBit (∑ i ∈ T, check test tw i x y)

omit [Fintype E] [Fintype B] [DecidableEq E] in
lemma xorSum (f : I → Bit) (S T : Finset I) :
    ∑ i ∈ S ∆ T, f i = (∑ i ∈ S, f i) + ∑ i ∈ T, f i := by
  have hs : S ∆ T = (S ∪ T) \ (S ∩ T) := by
    ext; simp [mem_symmDiff]; tauto
  have sub : S ∩ T ⊆ S ∪ T := (inter_subset_left).trans subset_union_left
  have H := sum_sdiff (f:=f) sub
  rw [hs, ← sum_union_inter, ← H]
  simp [add_assoc, show ∀ a : Bit, a + a = 0 by decide]

omit [Fintype B] [DecidableEq E] [DecidableEq I] in
theorem edge_empty (test : I → E → Bit) : edge test ∅ = ∅ := by simp [edge]

omit [Fintype B] in
theorem edge_xor (test : I → E → Bit) (S T : Finset I) :
    edge test (S ∆ T) = edge test S ∆ edge test T := by
  ext e
  simp only [edge, mem_filter, mem_univ, true_and, mem_symmDiff, xorSum]
  exact (show ∀ a b : Bit, a+b ≠ 0 ↔ (a ≠ 0 ∧ ¬b ≠ 0) ∨ (b ≠ 0 ∧ ¬a ≠ 0)
    by decide) _ _

omit [DecidableEq E] in
theorem chars_mul (test : I → E → Bit) (tw : I → Word E B → Bit) (S T : Finset I)
    (x y : Word E B) :
    chars test tw (S ∆ T) x y = chars test tw S x y * chars test tw T x y := by
  simp only [chars,of_apply,xorSum,sign_mul]

omit [DecidableEq E] [DecidableEq I] in
theorem chars_expand (test : I → E → Bit) (tw : I → Word E B → Bit)
    (T : Finset I) (x y : Word E B) :
    chars test tw T x y = signBit (∑ i ∈ T, tw i y) *
      signBit (∑ e ∈ edge test T, dotB (x e) (y e)) := by
  simp only [chars,of_apply,check,sum_add_distrib,sign_mul]
  congr 2
  rw [sum_comm]
  unfold edge
  rw [sum_filter]
  apply sum_congr rfl
  intro e _
  rw [← sum_mul]
  rcases (show ∀ a : Bit, a=0 ∨ a=1 by decide) (∑ i ∈ T, test i e) with h|h <;> simp [h]

def subword (S : Finset E) (x : Word E B) : Word S B := fun i => x i.val

omit [Fintype E] [DecidableEq E] in
theorem subword_dot (S : Finset E) (x y : Word E B) :
    dotW (subword S x) (subword S y) = ∑ e ∈ S, dotB (x e) (y e) := by
  exact Finset.sum_coe_sort S (fun i => dotB (x i) (y i))

omit [DecidableEq I] in
theorem cancelBlocks (test : I → E → Bit) (tw : I → Word E B → Bit)
    (T : Finset I) (x y : Word E B) :
    mask (walsh E B) (chars test tw T) x y =
      signBit (∑ i ∈ T, tw i y) * signBit
      (dotW (subword (edge test T)ᶜ x) (subword (edge test T)ᶜ y)) := by
  change signBit (dotW x y) * chars test tw T x y = _
  rw [chars_expand,subword_dot]
  unfold dotW
  rw [← sum_add_sum_compl (edge test T), sign_mul]
  have h (a b c : Bit) : signBit a * signBit b * (signBit c * signBit a) =
      signBit c * signBit b := by
    rw [show ∀ u v w : ℝ, u*v*(w*u) = (u*u)*(w*v) by intros;ring,sign_self,one_mul]
  exact h _ _ _


omit [DecidableEq I] in
theorem block_rank (test : I → E → Bit) (tw : I → Word E B → Bit)
    (T : Finset I) :
    (mask (walsh E B) (chars test tw T)).rank ≤
      (2^Fintype.card B)^(Fintype.card E - (edge test T).card) := by
  let S := (edge test T)ᶜ
  let U : Matrix (Word E B) (Word S B) ℝ :=
    Matrix.of fun x i => if subword S x = i then 1 else 0
  let V : Matrix (Word S B) (Word E B) ℝ := Matrix.of fun i y =>
    signBit (∑ j ∈ T, tw j y) * signBit (dotW i (subword S y))
  have he : mask (walsh E B) (chars test tw T) = U * V := by
    ext x y
    rw [cancelBlocks]
    simp [U,V,Matrix.mul_apply,ite_mul,S]
  rw [he]
  refine (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans ?_)
  simp [Word,Bit,Fintype.card_fun,ZMod.card,S,card_compl]

omit [DecidableEq E] [DecidableEq I] in
theorem char_abs (test : I → E → Bit) (tw : I → Word E B → Bit)
    (T : Finset I) (x y : Word E B) : |chars test tw T x y| = 1 := by
  simp [chars]
omit [DecidableEq E] [DecidableEq I] in
theorem trunc_entry (test : I → E → Bit) (tw : I → Word E B → Bit)
    (P : Finset (Finset I)) (x y : Word E B) :
    walsh E B x y * trunc (walsh E B) (chars test tw) P x y =
      ∑ T ∈ P, chars test tw T x y := by
  simp only [trunc,Matrix.sum_apply,mul_sum]
  apply sum_congr rfl
  intro T _
  change signBit (dotW x y) * (signBit (dotW x y) * _) = _
  rw [← mul_assoc, sign_self,one_mul]

omit [DecidableEq E] [DecidableEq I] in
theorem trunc_bounds (test : I → E → Bit) (tw : I → Word E B → Bit)
    (P : Finset (Finset I)) (x y : Word E B) :
    |trunc (walsh E B) (chars test tw) P x y| ≤ P.card ∧
    |walsh E B x y * trunc (walsh E B) (chars test tw) P x y| ≤ P.card := by
  have h : |walsh E B x y * trunc (walsh E B) (chars test tw) P x y| ≤ P.card := by
    rw [trunc_entry]
    exact (abs_sum_le_sum_abs _ _).trans (by simp [char_abs])
  exact ⟨by simpa only [abs_mul,walsh,of_apply,sign_abs,one_mul] using h,h⟩
end StrictRank
