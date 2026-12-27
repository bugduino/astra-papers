import Agreement.Bilinear
import Mathlib.Data.Nat.Lattice

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F : Type} [Field F] {n w : ℕ}

def exactCost (F : Type) [Field F] (n w : ℕ) : Prop :=
  ∃ (l m : Fin w → (Mat F n →ₗ[F] F)) (z : Fin w → Mat F n),
    ∀ A X, A*X = ∑ i, (l i A * m i X) • z i

/-- Ordinary tensor rank of multiplication over F. -/
def ordinaryRank (F : Type) [Field F] (n : ℕ) := sInf {k | exactCost F n k}

theorem extract_cost {b : ℝ} (h : Scheme (⊤ : Submodule F (Mat F n)) ⊤ (fun A X => A*X) b) :
    ∃ k : ℕ, (k:ℝ) ≤ b ∧ exactCost F n k := by
  obtain ⟨I,fi,l,m,z,hb,eq⟩ := h
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,hb,l ∘ e,m ∘ e,z ∘ e,?_⟩
  intro A X
  exact (eq A trivial X trivial).trans (e.sum_comp (fun i => (l i A * m i X) • z i)).symm

theorem rank_le {b : ℝ} (h : Scheme (⊤ : Submodule F (Mat F n)) ⊤ (fun A X => A*X) b) :
    (ordinaryRank F n : ℝ) ≤ b := by
  obtain ⟨k,hk,hc⟩ := extract_cost h
  have e : ordinaryRank F n ≤ k := Nat.sInf_le (s:={w | exactCost F n w}) hc
  exact (Nat.cast_le.mpr e).trans hk

theorem exact_at_rank (F : Type) [Field F] (n : ℕ) : exactCost F n (ordinaryRank F n) := by
  apply Nat.sInf_mem (s:={k | exactCost F n k})
  let B := finBasis F (Mat F n)
  let d := finrank F (Mat F n)
  let E (i : Fin d) := LinearMap.mulLeft F (B i)
  have he (A X : Mat F n) : ∑ i : Fin d, B.coord i A • E i X = A*X := by
    have := congrArg (fun M => M*X) (B.sum_repr A)
    simpa only [sum_mul,smul_mul_assoc] using this
  have eq : (fun A X => ∑ i : Fin d, B.coord i A • E i X) = (fun A X : Mat F n => A*X) :=
    funext fun A => funext (he A)
  have h := residual_scheme (⊤ : Submodule F (Mat F n)) ⊤ B.coord E d
    (fun i => Nat.cast_le.mpr (E i).finrank_range_le)
  rw [eq] at h
  obtain ⟨k,_,e⟩ := extract_cost h
  exact ⟨k,e⟩
end
end Agreement
