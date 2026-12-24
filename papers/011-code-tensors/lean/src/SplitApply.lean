import SplitList
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [Nonempty A] {I : Finset R} {n r : ℕ}

def MixedMovingBound (A : Type) [Fintype A] (t s K B : ℕ) (p : ℝ) :=
  ∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = 2*t →
    ∀ x : ArrayOn L A, x ∈ closure (Joined s K (Partitions B)) → PartialCap t x (p * mass x)

omit [Fintype A] [Nonempty A] in
theorem joined_right {x y : ArrayOn R A} {s K B : ℕ}
    (hx : x ∈ closure {x | Arithmetic s K x}) (hy : Partitions B y) :
    x+y ∈ closure (Joined s K (Partitions B)) := by
  have E : Set.MapsTo (fun z => z+y) {z | Arithmetic s K z} (Joined s K (Partitions B)) :=
    fun z hz => ⟨z,y,hz,hy,rfl⟩
  exact E.closure (continuous_id.add continuous_const) hx

omit [Nonempty A] in
theorem PartialCap.smul {t : ℕ} {x : ArrayOn R A} {p : ℝ}
    (h : PartialCap t x (p * mass x)) (z : ℂ) : PartialCap t (z • x) (p * mass (z • x)) := by
  intro D hd
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,← mul_sum,mul_pow,mass_smul]
  rw [mul_left_comm p]
  exact mul_le_mul_of_nonneg_left (h D hd) (sq_nonneg _)

namespace Layout
variable (F : Layout I n r)
theorem branch_cap {t s K B : ℕ} (ht : 1 ≤ t) (size : Fintype.card ↥F.L = 2*t)
    (hn : 0 < n) {p : ℝ} (H : MixedMovingBound A t (3^n*s) K B p)
    {x : ArrayOn ↥Iᶜ A} (h : x ∈ Joined s K (Partitions B)) :
    ∃ b : ℕ, b ≤ B ∧ ∃ (sets : Fin b → Fin n → Prop) (g : Fin b → labels A n → ℂ),
      (∀ i, ∃ k, sets i k) ∧ (∀ i, localOn (sets i) (g i)) ∧
        ∀ (law : Law) (v : Plan A n), (∀ ω i, Kills (v ω) (sets i) (g i)) →
        ∀ ω, PartialCap t (fun i => branch law v (F.asInput x) (ω,i))
          (p * mass (fun i => branch law v (F.asInput x) (ω,i))) := by
  obtain ⟨y,z,hy,hz,rfl⟩ := h
  obtain ⟨b,hb,sets,g,ha,hg,kill⟩ := F.split_list (by omega) hn hz
  refine ⟨b,hb,sets,g,ha,hg,?_⟩
  intro law v zero ω
  have E : contractInput (v ω) (F.asInput (y+z)) ∈
      closure (Joined (3^n*s) K (Partitions B)) := by
    rw [F.contract_sum]
    exact joined_right (F.contract_cost (v ω) hy) (kill _ (zero ω))
  exact (H _ size _ E).smul (Real.sqrt (sampleProb law ω) : ℂ)
end Layout
end Candidate
