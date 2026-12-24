import Hidden
import Fork
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {A S T P Q : Type} [AddCommGroup A] [AddCommGroup S] [AddCommGroup T]
  [AddCommGroup P] [AddCommGroup Q]

namespace Scheme
variable [Fintype S] [Fintype T] (F : Scheme A S P) (G : Scheme A T Q)

theorem kernel_single (A : Type) [AddCommGroup A] (h c : ℝ) :
    (single A h).kernelSize c = 1 := by
  rw [kernelSize,multiplicity,Fintype.sum_unique]
  exact if_pos ((single A h).see_zero c)

theorem joint_zero (c : ℝ) (a b : A) :
    (∑ z : S × T, if (F.see c a z.1,G.see c b z.2) = 0 then (1:ℕ) else 0) =
      F.multiplicity c a 0 * G.multiplicity c b 0 := by
  rw [Fintype.sum_prod_type,multiplicity,multiplicity,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  change (if (F.see c a s,G.see c b t) = ((0,0) : P × Q) then (1:ℕ) else 0) = _
  by_cases f : F.see c a s = 0 <;> simp [f]

theorem mask_eq {p q : Prop} {a : Decidable p} {b : Decidable q} (h : p ↔ q) :
    @ite ℕ p a 1 0 = @ite ℕ q b 1 0 := by
  letI := a
  letI := b
  by_cases a : p
  · rw [if_pos a,if_pos (h.mp a)]
  · rw [if_neg a,if_neg (mt h.mpr a)]

theorem kernel_copy (c : ℝ) :
    (F.copy G).kernelSize c = F.kernelSize c * G.kernelSize c :=
  by
    rw [← show F.multiplicity c 0 0 = F.kernelSize c by rfl,← show G.multiplicity c 0 0 = G.kernelSize c by rfl,← joint_zero]
    apply sum_congr rfl
    intro z _
    apply mask_eq; rfl

variable [Fintype A]
theorem kernel_split (c : ℝ) :
    (F.splitLetter G).kernelSize c =
    (if c ≤ max F.height G.height then 1 else Fintype.card A) * (F.kernelSize c * G.kernelSize c) := by
  have E (a : A) :
      F.multiplicity c a 0 * G.multiplicity c (0-a) 0 =
      if c ≤ max F.height G.height → a=0 then F.kernelSize c * G.kernelSize c else 0 := by
    have H := F.conditional_count c 0 a 0
    have K := G.conditional_count c 0 (0-a) 0
    rw [F.see_zero] at H
    rw [G.see_zero] at K
    rw [H,K]
    simp only [le_max_iff]
    by_cases h : a = 0
    · simp [h]
    · by_cases f : c ≤ F.height <;> by_cases g : c ≤ G.height <;> simp [h,f,g]
  trans (∑ x : A × S × T, if (F.see c x.1 x.2.1,G.see c (0-x.1) x.2.2) = 0
      then (1:ℕ) else 0)
  · apply sum_congr rfl
    intro z _
    apply mask_eq; rfl
  rw [Fintype.sum_prod_type]
  simp_rw [joint_zero,E]
  by_cases H : c ≤ max F.height G.height <;> simp [H]

end Scheme
end Candidate.Row
