import Sparse
import Transfer

namespace Astra
noncomputable section
open Classical Finset Module Submodule Matrix MvPolynomial
variable {I J L T C : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype T] [Fintype C]
variable {z h k : ℕ}

lemma diag_apply [DecidableEq L] (N : L → Matrix I J ℝ) (x : V (J × L)) (i : I) (l : L) :
    (blockDiagonal N *ᵥ x) (i,l) = (N l *ᵥ fun j => x (j,l)) i := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul]

lemma diag_nullity [DecidableEq L] (N : L → Matrix I J ℝ) :
    finrank ℝ (LinearMap.ker (blockDiagonal N).mulVecLin) +
        (∑ l, (N l).rank) ≤ Fintype.card J * Fintype.card L := by
  let Z := LinearMap.ker (blockDiagonal N).mulVecLin
  let Y l := LinearMap.ker (N l).mulVecLin
  have slice_mem (x : Z) (l : L) : (fun j => x.val (j,l)) ∈ Y l := by
    change (N l *ᵥ fun j => x.val (j,l)) = 0
    ext i
    rw [← diag_apply]
    exact congrFun (show blockDiagonal N *ᵥ x.val = 0 from x.property) _
  let f : Z →ₗ[ℝ] (∀ l, Y l) :=
    { toFun := fun x l => ⟨_,slice_mem x l⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    ext ⟨j,l⟩
    exact congrFun (congrArg Subtype.val (congrFun he l)) j
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi_fintype] at h
  refine (Nat.add_le_add_right h _).trans ?_
  rw [← sum_add_distrib]
  have each (l : L) : finrank ℝ (Y l) + (N l).rank = Fintype.card J := by
    rw [Nat.add_comm]
    exact ((N l).mulVecLin.finrank_range_add_finrank_ker).trans (finrank_pi ℝ)
  simp [each,Nat.mul_comm]

def stacked (A : L → J → I → ℤ) (p : Pattern I z h) (k : ℕ) (l : L) :
    Matrix (Fin k) J (Poly (Vars I z h k)) := Matrix.of fun i j =>
      ∑ r : I, (A l j r : ℝ) • component p i r

def system (T : Type) (A : L → J → I → ℤ) (p : Pattern I z h) (k : ℕ) :
    Matrix (Fin k × (L × T)) (J × (L × T)) (Poly (Vars I z h k)) :=
  blockDiagonal (fun a => stacked A p k a.1)

lemma system_degree (A : L → J → I → ℤ) (p : Pattern I z h) (i : Fin k × (L × T))
    (j : J × (L × T)) : (system T A p k i j).totalDegree ≤ 2 := by
  rw [system,blockDiagonal_apply]
  split
  · simp only [stacked,Matrix.of_apply]
    exact totalDegree_finsetSum_le fun r _ =>
      (totalDegree_smul_le _ _).trans (component_deg _ _ _)
  · simp

def viewed (A : L → J → I → ℤ) (v : Fin k → V I) (l : L) :
    Matrix (Fin k) J ℝ := Matrix.of fun i => action ℝ (A l) (v i)

lemma viewed_rank (A : L → J → I → ℤ) (v : Fin k → V I) (l : L) :
    (viewed A v l).rank =
      finrank ℝ ((span ℝ (Set.range v)).map (action ℝ (A l))) := by
  rw [rank_eq_finrank_span_row,map_span,← Set.range_comp]
  rfl

lemma system_eval (T : Type) (A : L → J → I → ℤ) (v : Fin k → V I)
    (p : Pattern I z h) (x : V (Vars I z h k))
    (hx : ∀ i j, eval x (component p i j) = v i j) :
    (system T A p k).map (eval x) =
      blockDiagonal (fun a : L × T => viewed A v a.1) := by
  ext i j
  simp only [system,blockDiagonal_apply,map_apply]
  split
  · simp only [stacked,viewed,action,Matrix.of_apply,LinearMap.coe_mk,AddHom.coe_mk,
      smul_eq_C_mul,map_sum,map_mul,eval_C,hx]
  · exact map_zero _

def localRow (A : L → J → I → ℤ) (y : V (J × (L × T))) (a : L × T) : V I :=
  fun i => ∑ j : J, y (j,a) * (A a.1 j i : ℝ)

lemma annihilated (A : L → J → I → ℤ) (v : Fin k → V I)
    (y : V (J × (L × T))) (h : ∀ i a, form (v i) (localRow A y a) = 0) :
    blockDiagonal (fun a : L × T => viewed A v a.1) *ᵥ y = 0 := by
  ext ⟨i,a⟩
  rw [diag_apply]
  change (∑ j, (∑ r, (A a.1 j r : ℝ) * v i r) * y (j,a)) = 0
  simp_rw [sum_mul]
  rw [sum_comm]
  rw [← h i a]
  simp only [form,localRow,mul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  ring

lemma null_bound (A : L → J → I → ℤ) (v : Fin k → V I) {m : ℕ}
    (hv : LinearIndependent ℝ v) (ha : RankSum ℝ A k m) :
    finrank ℝ (LinearMap.ker
      (blockDiagonal (fun a : L × T => viewed A v a.1)).mulVecLin) ≤
      Fintype.card J * (Fintype.card L * Fintype.card T) - m * Fintype.card T := by
  have d := diag_nullity (fun a : L × T => viewed A v a.1)
  have he := ha (span ℝ (Set.range v)) ((finrank_span_eq_card hv).trans (Fintype.card_fin _))
  rw [Fintype.sum_prod_type,Fintype.card_prod] at d
  simp only [sum_const,card_univ,smul_eq_mul,viewed_rank,← mul_sum] at d
  have ht := Nat.mul_le_mul_left (Fintype.card T) he
  rw [Nat.mul_comm m]
  omega

#print axioms null_bound
end
end Astra
