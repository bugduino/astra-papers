import ContractRows
import Leibniz

/-! Complexity of product contraction on stationary rows in 535 and
539. All directions can be chosen after seeing the entire sum. -/
noncomputable section
namespace Candidate
open MvPolynomial Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q]

def mergeRows (S : Finset R) (a : S → Q) (b : ↥Sᶜ → Q) (i : R) :=
  if h : i ∈ S then a ⟨i,h⟩ else b ⟨i,mem_compl.mpr h⟩

omit [Fintype Q] in
theorem merge_left (S : Finset R) (a : S → Q) (b : ↥Sᶜ → Q) :
    readRows S (mergeRows S a b) = a := by
  ext1 i
  simp [readRows,mergeRows,i.property]

omit [Fintype Q] in
theorem merge_right (S : Finset R) (a : S → Q) (b : ↥Sᶜ → Q) :
    readRows Sᶜ (mergeRows S a b) = b := by
  ext1 i
  simp [readRows,mergeRows,mem_compl.mp i.property]

omit [Fintype Q] in
theorem label_merge (S : Finset R) (a : S → Q) (b : ↥Sᶜ → Q) :
    smallLabel Sᶜ b + smallLabel S a = label (mergeRows S a b) := by
  let x := mergeRows S a b
  have E : mark Sᶜ x + mark S x = label x := by
    exact sum_compl_add_sum _ _
  rw [← show x = mergeRows S a b from rfl,← E,mark_local,mark_local]
  simp only [x,merge_left,merge_right,smallLabel]

omit [Fintype R] [Fintype Q] [DecidableEq R] in
theorem small_measured (S : Finset R) (p : Poly (R × Q)) (a : S → Q)
    (hf : Function.Injective (fun y : S × Q => (y.1.val,y.2))) :
    measured (killCompl hf p) a = coeff (smallLabel S a) p := by
  rw [measured,restriction_coeff]
  congr 1
  let f := fun y : S × Q => (y.1.val,y.2)
  change Finsupp.mapDomain.addMonoidHom f (label a) = _
  rw [label,map_sum]
  exact sum_congr rfl fun _ _ => Finsupp.mapDomain_single

def stationary (S : Finset R) (v : R → Q → ℂ) (x : ArrayOn R Q) : ArrayOn ↥Sᶜ Q :=
  fun b => ∑ a : S → Q, smallWeight v S a * x (mergeRows S a b)

theorem stationary_cost (S : Finset R) (v : R → Q → ℂ) {p : Poly (R × Q)}
    {s : ℕ} (h : Costs s p) :
    ∃ q : Poly (↥Sᶜ × Q), Costs (3^S.card*s) q ∧
        measured q = stationary S v (measured p) := by
  obtain ⟨q,hq,E⟩ := contracted_coefficient h v S
  have hf : Function.Injective (fun y : ↥Sᶜ × Q => (y.1.val,y.2)) := by
    rintro ⟨i,c⟩ ⟨j,d⟩ h
    have e : (i.val,c) = (j.val,d) := h
    exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
  refine ⟨killCompl hf q,restriction_cost _ hf hq,?_⟩
  ext1 b
  rw [small_measured, E]
  · simp only [stationary,label_merge,measured]
  · intro i hi c
    exact small_off (fun e => mem_compl.mp e hi) _ _

theorem stationary_continuous (S : Finset R) (v : R → Q → ℂ) :
    Continuous (stationary S v) := by
  apply continuous_pi
  intro b
  exact continuous_finset_sum _ (fun a _ => continuous_const.mul (continuous_apply _))

theorem stationary_sums (S : Finset R) (v : R → Q → ℂ) (s L : ℕ) :
    Set.MapsTo (stationary S v) (closure {x | Arithmetic s L x})
      (closure {x | Arithmetic (3^S.card*s) L x}) := by
  apply Set.MapsTo.closure _ (stationary_continuous S v)
  intro x hx
  obtain ⟨ι,fi,p,hl,hp,E⟩ := hx
  choose q hq hmeas using fun i => stationary_cost S v (hp i)
  refine ⟨ι,fi,q,hl,hq,?_⟩
  intro b
  simp only [hmeas,stationary,E,mul_sum]
  rw [sum_comm]

theorem stationary_budget {h j s : ℕ} (hj : j ≤ Nat.sqrt h) {A : ℝ}
    (hs : s ≤ ⌊((2^(2*h) : ℕ) : ℝ)^A⌋₊) :
    3^j * s ≤ ⌊((2^(2*h) : ℕ) : ℝ)^(A+1)⌋₊ := by
  let q : ℕ := 2^(2*h)
  have hq : (0 : ℝ) < q := by unfold q; positivity
  have b : 3^j ≤ q := by
    unfold q
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) j).trans
      (Nat.pow_le_pow_right (by decide) (hj.trans (Nat.sqrt_le_self h)))
  apply Nat.le_floor
  have H : (s : ℝ) ≤ (q : ℝ)^A :=
    (Nat.cast_le.mpr hs).trans (Nat.floor_le (Real.rpow_nonneg hq.le A))
  rw [Nat.cast_mul, Real.rpow_add_one hq.ne', mul_comm]
  exact mul_le_mul H (Nat.cast_le.mpr b) (Nat.cast_nonneg _) (by positivity)

end Candidate
