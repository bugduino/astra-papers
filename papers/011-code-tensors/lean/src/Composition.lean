import Shifted

/-! The exact algebra in 540 for a finite outer Taylor polynomial. Its
coefficients F k are arbitrary polynomials in the price increments.
Here k designates the power of the increment of the code value. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {σ : Type}

def composed (F : ℕ → Poly σ) (n : ℕ) (p : Poly σ) : Poly σ :=
  ∑ k ∈ range (n+1), p^k * F k

theorem composed_succ (F : ℕ → Poly σ) (n : ℕ) (p : Poly σ) :
    composed F (n+1) p = F 0 + p * composed (fun k => F (k+1)) n p := by
  rw [composed, sum_range_succ',pow_zero,one_mul,add_comm,composed,mul_sum]
  congr 1
  exact sum_congr rfl fun k _ => by rw [pow_succ',mul_assoc]

theorem composed_const (F : ℕ → Poly σ) (n : ℕ) (p : Poly σ) (h : constantCoeff p = 0) :
    constantCoeff (composed F n p) = constantCoeff (F 0) := by
  cases n with
  | zero => simp [composed]
  | succ k => simp [composed_succ,h]

variable {R Q : Type} [Fintype R] [DecidableEq R] [DecidableEq Q]

theorem composed_decomposition (F : ℕ → Poly (R × Q)) (n : ℕ) (p : Poly (R × Q))
    (h : constantCoeff p = 0) (K : ℕ) (hk : 2^Fintype.card R ≤ K) :
    ∃ y : ArrayOn R Q, Partitions K y ∧
    measured (composed F (n+1) p) =
       constantCoeff (F 1) • measured p + (measured (F 0) + y) := by
  let G := fun k => F (k+1)
  refine ⟨_,proper_cost p (composed G n p) K hk,?_⟩
  have E (a b : Poly (R × Q)) : measured (a+b) = measured a + measured b :=
    funext fun _ => coeff_add _ _ _
  rw [composed_succ, E, increment_mul _ _ h,composed_const _ _ _ h,add_left_comm]

namespace HalfCode
variable [Fintype Q] {r : ℕ} (D : HalfCode R Q r) {I : Finset R}

def deltaZ (u : I → Q → ℂ) (x : ↥Iᶜ → Q → ℂ) :=
  D.shifted I u x - C (constantCoeff (D.shifted I u x))

/-- The non-geometric implication of 540, for the actual polynomial
increment. The mixed comparison is the only correlation premise. -/
theorem composed_signal [Nonempty ↥Iᶜ] (hi : I.card ≤ r) {s L K : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (hcomp : ProjectedComparison D I s L K ε)
    (hk : 2^Fintype.card ↥Iᶜ ≤ K)
    (u : I → Q → ℂ) (x : ↥Iᶜ → Q → ℂ)
    (F : ℕ → Poly (↥Iᶜ × Q)) (n : ℕ) (hx : Arithmetic s L (measured (F 0))) :
    (1-ε) * ‖constantCoeff (F 1)‖^2 * ((Fintype.card Q : ℝ)^(r-I.card) * ∏ i, mass (u i)) ≤
      mass (measured (composed F (n+1) (D.deltaZ u x))) := by
  have h : constantCoeff (D.deltaZ u x) = 0 := by simp [deltaZ]
  obtain ⟨y,hy,eq⟩ := composed_decomposition F n (D.deltaZ u x) h K hk
  have E : measured (D.deltaZ u x) = D.contract I (pure u) :=
    (increment_coeff _).trans (D.shifted_coeff I u x)
  rw [eq,E]
  have e := derivative_signal D hi he hcomp u (-constantCoeff (F 1)) _ _ hx hy
  simpa only [norm_neg,neg_smul,sub_eq_add_neg,← neg_add,mass,Pi.neg_apply] using e

end HalfCode
end Candidate
