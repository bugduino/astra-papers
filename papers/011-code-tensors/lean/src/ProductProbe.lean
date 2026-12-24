import PoolDegree
noncomputable section
namespace Candidate
open Finset
open scoped Classical ComplexConjugate
variable {B Ω C : Type} [Fintype B] [DecidableEq B] [Fintype Ω] {n : ℕ}

namespace FlatProbe
variable (P : FlatProbe B Ω)
def tensor (n : ℕ) : FlatProbe (Fin n → B) (Fin n → Ω) where
  col x ω := ∏ i, P.col (x i) (ω i)
  env ω := ∏ i, P.env (ω i)
  ortho x y := by
    have E := Fintype.prod_sum (κ := fun _ : Fin n => Ω)
      (fun i a => conj (P.col (x i) a) * P.col (y i) a)
    simp only [cross,map_prod,← prod_mul_distrib]
    rw [← E]
    change (∏ i, cross (P.col (x i)) (P.col (y i))) = _
    by_cases h : x=y
    · simp [P.ortho,h]
    · rw [if_neg h]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact prod_eq_zero (mem_univ i) (by rw [P.ortho,if_neg hi])
  flat x ω := by
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => P.flat _ _)
  unit := by
    simp only [← prod_pow]
    rw [← Fintype.prod_sum (fun (_ : Fin n) i => P.env i ^ 2)]
    simp [P.unit]
end FlatProbe

variable {I : Type} [DecidableEq C]
def rowTest (x : I × (Fin n → B) → ℂ) (z : Fin n → B → ℂ) (i : I) :=
  ∑ b, x (i,b) * ∏ j, z j (b j)

def byRow (P : FlatProbe B Ω) (f : Fin n → B → C)
    (k : Fin n → C) (ω : Fin n → Ω) (j : Fin n) (b : B) :=
  if f j b = k j then P.col b (ω j) else 0

theorem pool_byRow (P : FlatProbe B Ω) (x : I × (Fin n → B) → ℂ)
    (f : Fin n → B → C) (k : Fin n → C) (ω : Fin n → Ω) :
    pool (P.tensor n) (fun a j => f j (a j)) x k ω = rowTest x (byRow P f k ω) := by
  funext i
  apply sum_congr rfl
  intro b _
  by_cases e : (fun j => f j (b j)) = k
  · rw [sectionBy,if_pos e]
    apply congrArg (x (i,b) * ·)
    change (∏ j, P.col (b j) (ω j)) = ∏ j, byRow P f k ω j (b j)
    exact prod_congr rfl fun j _ => (if_pos (congrFun e j)).symm
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    rw [sectionBy,if_neg e,zero_mul,prod_eq_zero (mem_univ j) (if_neg hj),mul_zero]
end Candidate
