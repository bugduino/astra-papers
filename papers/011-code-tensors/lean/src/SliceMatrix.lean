import PinnedEstimate
import SliceNorm
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped ComplexConjugate Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}
variable (C : HalfCode R Q r) {P K L I : Finset R}

def sliceMatrix (a : P → Q) (K L : Finset R) (z : C.Pinned P a → ℂ)
    (x : K → Q) (y : L → Q) :=
  ∑ w : C.Pinned P a, if x = C.read K w.val then
    if y = C.read L w.val then z w else 0 else 0

theorem slice_pair (a : P → Q) (z : C.Pinned P a → ℂ)
    (f : (K → Q) → ℂ) (g : (L → Q) → ℂ) :
    cross f (Mask.applyRow (C.sliceMatrix a K L z) g) =
      ∑ w : C.Pinned P a, conj (f (C.read K w.val)) * z w * g (C.read L w.val) := by
  have E (x : K → Q) :
      Mask.applyRow (C.sliceMatrix a K L z) g x =
       ∑ w : C.Pinned P a, if x = C.read K w.val then z w * g (C.read L w.val) else 0 := by
    simp only [Mask.applyRow,sliceMatrix,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    by_cases h : x = C.read K w.val <;> simp [h,ite_mul]
  simp only [cross,E,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  simp [mul_ite,mul_assoc]

theorem slice_magnitude (a : P → Q) (z : C.Pinned P a → ℂ)
    (u : R → Q → ℂ) {c : ℝ} (hz : ∀ w, ‖z w‖ = c * block u I w.val.val)
    (f : (K → Q) → ℂ) (g : (L → Q) → ℂ) :
    ‖cross f (Mask.applyRow (C.sliceMatrix a K L z) g)‖ ≤ c * C.sliceTest a I K L u f g := by
  rw [C.slice_pair]
  apply (norm_sum_le _ _).trans
  rw [sliceTest,mul_sum]
  apply sum_le_sum
  intro w _
  rw [norm_mul,norm_mul,Complex.norm_conj,hz]
  exact le_of_eq (by ring)

theorem slice_operator [Nonempty Q] (a : P → Q) {t : ℕ} (ht : 1 ≤ t)
    (hK : 1 ≤ K.card) (hL : 1 ≤ L.card) (hp : P.card < r)
    (hi : I.card+t=r) (hs : K.card+L.card+P.card+I.card=2*r)
    (ki : Disjoint K I) (li : Disjoint L I)
    (kp : Disjoint K P) (lp : Disjoint L P) (ip : Disjoint I P)
    {θ : ℝ} (pos : 0 ≤ θ) (up : θ ≤ 1) (low : 1 ≤ θ * Fintype.card Q)
    (N : R → ℝ) (hw : ∀ i ∈ I, 0 ≤ N i) (h : 1 ≤ ∏ i ∈ I, θ * N i)
    (u : R → Q → ℂ) (unit : ∀ i ∈ I, mass (u i) = 1)
    (cap : ∀ i ∈ I, ∀ b, ‖u i b‖^2 * N i ≤ 4)
    (z : C.Pinned P a → ℂ)
    (hz : ∀ w, ‖z w‖ = (Real.sqrt ((Fintype.card Q : ℝ)^t))⁻¹ * block u I w.val.val) :
    Mask.Operator (C.sliceMatrix a K L z) (θ^P.card * (4^I.card / Fintype.card Q)) := by
  intro f g
  refine (pow_le_pow_left₀ (norm_nonneg _) (C.slice_magnitude a z u hz f g) 2).trans ?_
  have hq : (0:ℝ) < Fintype.card Q := by positivity
  have H := C.pinned_estimate a ht hK hL hp hi hs ki li kp lp ip pos up low N hw h u unit cap f g
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  apply (inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card Q : ℝ)^t)).mpr
  apply le_of_mul_le_mul_left _ hq
  refine H.trans (le_of_eq ?_)
  field_simp
  ring

end Candidate.HalfCode
