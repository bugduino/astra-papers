import Agreement.Extensions
namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {ρ : ℝ}

/-- The field, extension degree, width and readout may all be chosen.
There is no multiplication-cost assumption in the set of feasible prices. -/
def prices (F : Type) [Field F] [Fintype F] (n : ℕ) (ρ : ℝ) : Set ℕ :=
  {z | ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : FiniteDimensional F K)
    (w : ℕ) (A B : Fin w → Mat F n → K) (L : (Fin w → K) →ₗ[F] Mat F n)
    (a b : Mat F n → Mat F n),
    z = finrank F K * w ∧ ρ ≤ (randomMat F n).success (randomMat F n)
      (fun X Z => a X + b Z + L (fun i => A i X * B i Z) = X*Z)}

theorem base_price (F : Type) [Field F] [Fintype F] (n : ℕ) (h : ρ ≤ 1) :
    ordinaryRank F n ∈ prices F n ρ := by
  obtain ⟨l,m,z,e⟩ := exact_at_rank F n
  let L : (Fin (ordinaryRank F n) → F) →ₗ[F] Mat F n :=
    ∑ i, (LinearMap.proj i).smulRight (z i)
  have he (A X : Mat F n) : L (fun i => l i A * m i X) = A*X := by
    simpa [L,LinearMap.sum_apply] using (e A X).symm
  refine ⟨F,inferInstance,inferInstance,inferInstance,ordinaryRank F n,
    fun i A => l i A,fun i X => m i X,L,0,0,by simp,?_⟩
  simpa [Law.success,he,
    Law.full,mul_one,Law.total] using h

/-- The factor comparison even if the extension is selected to minimize price. -/
theorem minimum_price
    (ext : ∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K], CitedMultiplication F K)
    (hn : 96 ≤ n) (hp : 0 < ρ) (h : ρ ≤ 1)
    (budget : cost F ρ ≤ (n:ℝ)^2/1024) :
    ∃ z, IsLeast (prices F n ρ) z ∧ z ≤ ordinaryRank F n ∧
      (ordinaryRank F n:ℝ) ≤ 432000*cost F ρ*z := by
  let z := sInf (prices F n ρ)
  have e := base_price F n h
  have mem : z ∈ prices F n ρ := Nat.sInf_mem ⟨_,e⟩
  refine ⟨z,⟨mem,fun _ h' => Nat.sInf_le h'⟩,Nat.sInf_le e,?_⟩
  obtain ⟨K,f,alg,fd,w,A,B,L,a,b,price,win⟩ := mem
  have r := (extension_uniform (ext K) A B L a b hn hp win budget).2
  rw [price,Nat.cast_mul]
  linarith only [r]
end
end Agreement
