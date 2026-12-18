import Interpolation
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.CommRing
namespace Astra
noncomputable section
open Classical Finset Module Submodule Matrix MvPolynomial
variable {σ α β ι : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype ι]

lemma poly_det_degree [DecidableEq β] (M : Matrix β β (Poly σ))
    {D : ℕ} (h : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card β * D := by
  rw [det_apply']
  apply totalDegree_finsetSum_le
  intro π _
  have hs : ((↑(↑(Equiv.Perm.sign π) : ℤ) : Poly σ)).totalDegree = 0 := by
    rw [← map_intCast (C : ℝ →+* Poly σ),totalDegree_C]
  refine (totalDegree_mul _ _).trans ?_
  rw [hs,zero_add]
  simpa only [card_univ] using prod_degree univ (fun i => M (π i) i) (D:=D) (fun i _ => h _ _)

lemma cramer_value [DecidableEq β] (M : Matrix β β ℝ) (x : V β) (i : β) :
    (M.updateCol i (M *ᵥ x)).det = x i * M.det := by
  rw [← cramer_apply,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,
    smul_mulVec_assoc,one_mulVec,Pi.smul_apply,smul_eq_mul,mul_comm]

/-- Recover grid vectors from an injective system of polynomial equations.
Gram matrices avoid a simultaneous choice of nonsingular row and column
minors. Coefficients and right sides have degree at most two. -/
theorem gram_grid (M : Matrix α β (Poly σ)) (b : α → Poly σ)
    (degree : ∀ i j, (M i j).totalDegree ≤ 2) (rhs : ∀ i, (b i).totalDegree ≤ 2)
    (grid : Finset ℝ) (y : ι → V β) (x : ι → V σ)
    (hinj : Function.Injective y) (hy : ∀ i j, y i j ∈ grid)
    (hk : ∀ i, LinearMap.ker (M.map (eval (x i))).mulVecLin = ⊥)
    (he : ∀ i, (M.map (eval (x i))) *ᵥ y i = (eval (x i)) ∘ b) :
    Fintype.card ι ≤
      (Fintype.card β * ((grid.card - 1)*(Fintype.card β * 4)) + 1)^Fintype.card σ := by
  let G := Mᵀ * M
  let B := Mᵀ *ᵥ b
  have gd (i j) : (G i j).totalDegree ≤ 4 := by
    simp only [G,Matrix.mul_apply,transpose_apply]
    apply totalDegree_finsetSum_le
    exact fun a _ => (totalDegree_mul _ _).trans (Nat.add_le_add (degree _ _) (degree _ _))
  have bd (i) : (B i).totalDegree ≤ 4 := by
    simp only [B,mulVec,dotProduct,transpose_apply]
    apply totalDegree_finsetSum_le
    exact fun a _ => (totalDegree_mul _ _).trans (Nat.add_le_add (degree _ _) (rhs _))
  have gram (i) : G.map (eval (x i)) =
      (M.map (eval (x i)))ᵀ * M.map (eval (x i)) := by
    ext a b
    simp [G,Matrix.mul_apply,map_sum]
  let P (j : β) := (G.updateCol j B).det
  apply grid_bound (D:=Fintype.card β * 4) P G.det grid y x hinj hy
  · intro i
    rw [RingHom.map_det]
    change (G.map (eval (x i))).det ≠ 0
    rw [gram]
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (((M.map (eval (x i)))ᵀ * M.map (eval (x i))).mulVecLin)
    apply (LinearMap.ker_eq_bot).mp
    rw [ker_mulVecLin_transpose_mul_self,hk]
  · intro i j
    let e := eval (x i)
    have eb : e ∘ B = G.map e *ᵥ y i := by
      change _ = G.map (eval (x i)) *ᵥ _
      rw [gram,← mulVec_mulVec,he]
      ext z
      simp [B,e,Matrix.mulVec,dotProduct,map_sum]
    simp only [P,RingHom.map_det]
    change ((G.updateCol j B).map e).det = y i j * (G.map e).det
    have hu : (G.updateCol j B).map e = (G.map e).updateCol j (e ∘ B) := by
      ext r c
      simp [Matrix.updateCol_apply,apply_ite e]
    rw [hu,eb,cramer_value]
  · intro j
    apply poly_det_degree
    intro a b
    rw [Matrix.updateCol_apply]
    split
    · exact bd _
    · exact gd _ _
  · exact poly_det_degree _ gd

#print axioms gram_grid
end
end Astra
