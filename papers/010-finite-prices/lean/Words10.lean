import PortMean
import Mathlib.Analysis.Normed.Ring.Basic
namespace Astra.Moment
noncomputable section
open Classical Finset
variable {A I L : Type} [Fintype I] [Fintype L] {n : ℕ}

def join (I : Type) (n : ℕ) : (Fin (n+1) → I) ≃ (I × (Fin n → I)) where
  toFun x := (x 0,fun j => x j.succ)
  invFun x := Fin.cases x.1 x.2
  left_inv := by intro x; funext j; cases j using Fin.cases <;> simp
  right_inv := by intro x; simp

def trade [DecidableEq I] (i : I) : Equiv.Perm (L × (I → L)) where
  toFun x := (x.2 i,Function.update x.2 i x.1)
  invFun x := (x.2 i,Function.update x.2 i x.1)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

section
variable [NormedRing A] [NormOneClass A]

def word (Y : I → A) : (n : ℕ) → (Fin n → I) → A
  | 0,_ => 1
  | n+1,w => Y (w 0) * word Y n (fun j => w j.succ)

lemma expand (Y : I → A) (n : ℕ) :
    (∑ i, Y i)^n = ∑ w : Fin n → I, word Y n w := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [pow_succ',ih,sum_mul]
    rw [← Equiv.sum_comp (join I n).symm (word Y (n+1)),Fintype.sum_prod_type]
    simp [word,join,mul_sum]

lemma norm_word {Y : I → A} (small : ∀ i, ‖Y i‖ ≤ 2) (w : Fin n → I) :
    ‖word Y n w‖ ≤ 2^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (small _) (ih _) (norm_nonneg _) (by norm_num))

lemma congr_word {Y Z : I → A} (w : Fin n → I) (h : ∀ j, Y (w j) = Z (w j)) :
    word Y n w = word Z n w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,word,h 0,ih _ (fun j => h j.succ)]

lemma single [DecidableEq I] (Y : L → A) (cen : ∑ l, Y l = 0)
    (x : I → L) (w : Fin n → I) (j : Fin n)
    (one : ∀ k, w k = w j → k = j) :
    ∑ l, word (Y ∘ Function.update x (w j) l) n w = 0 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have eq (l : L) : word (Y ∘ Function.update x (w 0) l) n (fun k => w k.succ) =
          word (Y ∘ x) n (fun k => w k.succ) := by
        apply congr_word; intro k
        have h : w k.succ ≠ w 0 := fun e => Fin.succ_ne_zero _ (one _ e)
        simp [h]
      simp only [word,eq,Function.comp_apply,Function.update_self,← sum_mul,cen,zero_mul]
    | succ j =>
      have h : w 0 ≠ w j.succ := fun e => Fin.succ_ne_zero _ (one _ e).symm
      have hh := ih (fun k => w k.succ) j (fun k e => Fin.succ_injective _ (one _ e))
      simp only [word,Function.comp_apply,Function.update_of_ne h,← mul_sum]
      rw [hh,mul_zero]

lemma vanish [DecidableEq I] [Nonempty L] [NormedAlgebra ℝ A]
    (Y : L → A) (cen : ∑ l, Y l = 0) (w : Fin n → I) (j : Fin n)
    (one : ∀ k, w k = w j → k = j) :
    ∑ x : I → L, word (Y ∘ x) n w = 0 := by
  let f (z : L × (I → L)) := word (Y ∘ z.2) n w
  have he := Equiv.sum_comp (trade (L:=L) (w j)) f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm] at he
  have hz (x : I → L) : ∑ l, f (trade (w j) (l,x)) = 0 := single Y cen x w j one
  simp only [hz,sum_const_zero,f,sum_const,card_univ] at he
  have hp : (Fintype.card L:ℝ) ≠ 0 := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℝ] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hp

end
end
end Astra.Moment
