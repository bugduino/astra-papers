import Arrays

/-! Finite-history version of the sharper cancellation estimate in 538.
The draw is represented by its columns, including square roots of the
probabilities. The orthogonality identity is the second moment condition.
Each history has its own projection. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J]

theorem cross_sq (x y : I → ℂ) : ‖cross x y‖^2 ≤ mass x * mass y :=
  (pow_le_pow_left₀ (norm_nonneg _) (cross_le _ _) 2).trans (overlap_sq _ _)

theorem cross_prod (x y : I × J → ℂ) :
    cross x y = ∑ i, cross (fun j => x (i,j)) (fun j => y (i,j)) := by
  simp [cross, Fintype.sum_prod_type]

theorem cross_sum_right (x y z : I → ℂ) :
    cross x (y+z) = cross x y + cross x z := by
  simp [cross, mul_add, sum_add_distrib]

theorem cross_sum_left (x y z : I → ℂ) :
    cross (x+y) z = cross x z + cross y z := by
  simp [cross, add_mul, sum_add_distrib]

theorem cross_adjoint (x y : I → ℂ) : cross x y = conj (cross y x) := by
  simp [cross, mul_comm]

/-- At each history the rejected and kept directions are orthogonal,
including for two different inputs. -/
structure Reject (I : Type) [Fintype I] where
  cut : (I → ℂ) → (I → ℂ)
  orth : ∀ x y, cross (cut x) (y - cut y) = 0

def Reject.keep (P : Reject I) (x : I → ℂ) := x - P.cut x

theorem Reject.split (P : Reject I) (x y : I → ℂ) :
    cross x y = cross x (P.keep y) + cross (P.cut x) (P.cut y) := by
  have ea : P.cut x + P.keep x = x := add_sub_cancel _ _
  have eb : P.keep y + P.cut y = y := sub_add_cancel _ _
  calc
    _ = cross x (P.keep y) + cross x (P.cut y) := by rw [← cross_sum_right, eb]
    _ = _ := by
      congr 1
      calc
        _ = cross (P.cut x + P.keep x) (P.cut y) := by rw [ea]
        _ = _ := by rw [cross_sum_left,cross_adjoint (P.keep x),keep,P.orth,map_zero,add_zero]

theorem Reject.clean (P : Reject I) (x y : I → ℂ) :
    cross x (P.keep y) = cross (P.keep x) (P.keep y) := by
  have ea : P.cut x + P.keep x = x := add_sub_cancel _ _
  calc
    _ = cross (P.cut x + P.keep x) (P.keep y) := by rw [ea]
    _ = _ := by rw [cross_sum_left,keep, P.orth, zero_add]

theorem Reject.energy (P : Reject I) (x : I → ℂ) :
    mass x = mass (P.keep x) + mass (P.cut x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, ← cross_self, ← cross_self, ← cross_self, P.split x x, P.clean]

structure Draw (I J : Type) [Fintype I] [Fintype J] where
  run : (I → ℂ) → (J → ℂ)
  iso : ∀ x y, cross (run x) (run y) = cross x y

theorem Draw.energy (Z : Draw I J) (x : I → ℂ) : mass (Z.run x) = mass x := by
  apply Complex.ofReal_injective
  rw [← cross_self, ← cross_self, Z.iso]

variable {H K : Type} [Fintype H] [Fintype K]

def Reject.history (P : H → Reject I) : Reject (H × I) where
  cut x p := (P p.1).cut (fun i => x (p.1,i)) p.2
  orth x y := by
    rw [cross_prod]
    exact sum_eq_zero fun h _ => (P h).orth (fun i => x (h,i)) (fun i => y (h,i))

def Draw.history (Z : H → Draw I J) : Draw (H × I) (H × J) where
  run x p := (Z p.1).run (fun i => x (p.1,i)) p.2
  iso x y := by
    rw [cross_prod,cross_prod x y]
    exact sum_congr rfl fun h _ => (Z h).iso (fun i => x (h,i)) (fun i => y (h,i))

def Draw.columns [DecidableEq I] (v : I → J → ℂ)
    (iso : ∀ i j, cross (v i) (v j) = if i = j then 1 else 0) : Draw I J where
  run x j := ∑ i, x i * v i j
  iso x y := by
    unfold cross
    simp only [map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    have pair (k : I) : ∑ j, conj (x k) * conj (v k j) * (y i * v i j) =
        conj (x k) * y i * cross (v k) (v i) := by
      rw [cross,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp [pair, iso]

end Candidate
