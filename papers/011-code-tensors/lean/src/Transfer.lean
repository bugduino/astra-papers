import ShiftCost
import Compression

/-! Complexity of the compression in 551. The closure is taken AFTER summing.
This permits cancellation of unbounded terms. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical

variable {S R Q : Type} [Fintype S] [Fintype R] [AddCommGroup Q]

def sums (S R Q : Type) [Fintype S] [Fintype R] (s L : ℕ) :
    Set (((S → Q) × (R → Q)) → ℂ) :=
  {x | ∃ (ι : Type) (iι : Fintype ι) (p : ι → Poly ((S ⊕ R) × Q)),
    letI := iι
    Fintype.card ι ≤ L ∧ (∀ i, Costs s (p i)) ∧ ∀ z, x z = ∑ i, table (p i) z}

theorem scale_cost {σ : Type} {s : ℕ} {p : Poly σ} (z : ℂ) (h : Costs s p) : Costs s (z • p) := by
  obtain ⟨L,hL,hc,hp⟩ := h
  exact ⟨L,hL,hc,.scale z hp⟩

omit [AddCommGroup Q] in
theorem scale_table (p : Poly ((S ⊕ R) × Q)) (z : ℂ) (a : S → Q) (b : R → Q) :
    table (z • p) (a,b) = z * table p (a,b) := by
  simp [table, measured, coeff_smul]

variable (S) {N : ℕ} (D : Fin N → RowShift R Q)

def avgCols (x : ((S → Q) × (R → Q)) → ℂ) (p : (S → Q) × (R → Q)) : ℂ :=
  (N : ℂ)⁻¹ * ∑ i, (D i).act (fun b => x (p.1,b)) p.2

omit [Fintype S] in
theorem avg_continuous : Continuous (avgCols S D) := by
  apply continuous_pi
  intro z
  exact continuous_const.mul (continuous_finset_sum _ (fun i _ =>
    continuous_const.mul (continuous_apply _)))

theorem avg_cost (s L : ℕ) :
    Set.MapsTo (avgCols S D) (sums S R Q s L) (sums S R Q s (N*L)) := by
  intro x hx
  obtain ⟨ι, iι, p, hl, hp, hx⟩ := hx
  let z := (N : ℂ)⁻¹
  refine ⟨Fin N × ι, inferInstance, fun ij =>
    z • ((D ij.1).pad S).transform (p ij.2), ?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left N hl
  · intro ij
    exact scale_cost z (((D ij.1).pad S).cost (hp ij.2))
  · rintro ⟨a,b⟩
    rw [Fintype.sum_prod_type, avgCols,mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [scale_table, RowShift.measure_right, RowShift.act, hx, mul_sum, z]

variable {S} [DecidableEq S] [DecidableEq R] [Fintype Q]
variable {T : Type} [AddCommGroup T] [Fintype T]

namespace Cut
variable (C : Cut (S → Q) T (R → Q))
variable (h : C.Additive) (size : Fintype.card (R → Q) = Fintype.card (S → Q)*Fintype.card T^2)

include h size in
theorem projector_cost (s L : ℕ) :
    Set.MapsTo C.projectCols (closure (sums S R Q s L))
        (closure (sums S R Q s (Fintype.card T ^ 2 * L))) := by
  obtain ⟨F,hF⟩ := C.expansion h size
  have eq : C.projectCols = avgCols S F := by
    funext x z
    change C.project (fun b => x (z.1,b)) z.2 = _
    rw [hF,avgCols,Nat.cast_pow,div_eq_mul_inv,mul_comm]
  rw [eq]
  exact (avg_cost S F s L).closure (avg_continuous S F)

include h size in
/- The non-geometric implication of 551. The hypothesis ranges over
*all* low-cost approximants to the original uncompressed indicator.
The output bound is relative to the norm of the compressed identity. -/
theorem compressed_separation {s L : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (comparison : ∀ y ∈ closure (sums S R Q s (Fintype.card T ^ 2 * L)),
      overlap C.indicator y ^ 2 ≤ ε * mass C.indicator * mass y)
    (x : ((S → Q) × (R → Q)) → ℂ) (hx : x ∈ closure (sums S R Q s L)) :
    (1-ε) * (Fintype.card (S → Q) : ℝ) ≤
      mass (eye (S → Q) - C.compressCols x) :=
  C.compression_error x hε (comparison _ (C.projector_cost h size s L hx))
end Cut
end Candidate
