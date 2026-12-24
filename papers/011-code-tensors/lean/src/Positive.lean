import From535
import PinRate
import PinTransfer

/-! Quantitative transfer to the positive price in 552. We only need
the signed angle test at the balanced zero pin, before compression. -/
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}

def ZeroTest (C : HalfCode R Q r) (I : Finset R) (P : Finset ↥I) (a : I → Q)
    (s L : ℕ) (ε : ℝ) :=
  ∀ y ∈ closure {y : ArrayOn ↥Iᶜ Q | Arithmetic s L y},
    ‖cross (C.contract I (pin P a 0)) y‖^2 ≤
      ε * mass (C.contract I (pin P a 0)) * mass y

def NearOrthogonal {U : Type} [Fintype U] (u v : U → ℂ) (ε : ℝ) :=
  ‖cross u v‖^2 ≤ ε * mass u * mass v ∧ (1-ε) * mass u ≤ mass (u-v)

namespace HalfCode
variable [AddCommGroup Q] (C : HalfCode R Q r) {I T : Finset R}
variable (dis : Disjoint I T) (sz : I.card + T.card = r)

theorem positive_pin (hc : ∀ u ∈ C.words, ∀ v ∈ C.words, u + v ∈ C.words)
    (P : Finset ↥I) (a : I → Q) {s : ℕ} {c β : ℝ}
    (hq : 4 ≤ Fintype.card Q) (hc' : 0 < c) (hb : 8*c ≤ β) (hu : 6*c ≤ 1)
    (hl : 1 ≤ 4*c*(2*r)) (ht : ((r-I.card : ℕ) : ℝ) ≤ c*(2*r))
    (h : ZeroTest C I P a s ⌊(Fintype.card Q : ℝ)^(β*Iᶜ.card)⌋₊
        ((Fintype.card Q : ℝ)^((-2*β)*Iᶜ.card)))
    (x : ArrayOn ↥Iᶜ Q)
    (hx : x ∈ closure {x | Arithmetic s ⌊(Fintype.card Q : ℝ)^(c*(2*r))⌋₊ x}) :
    NearOrthogonal (pin P a (tiny (Fintype.card Q) (2*r))) ((C.cut dis sz).compress x)
        ((Fintype.card Q : ℝ)^((-2*c)*(2*r))) := by
  let q := Fintype.card Q
  have hn : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have rle := C.enough I (by omega)
  have rl : (r : ℝ) ≤ Iᶜ.card := by exact_mod_cast rle
  have bm : β*r ≤ β*Iᶜ.card := mul_le_mul_of_nonneg_left rl (by linarith)
  have size := (projection_budget (q := q) (by omega) hb ht).trans (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ q by linarith) bm))
  have proj := C.vector_cost dis sz hc _ _ hx
  have sy := h _ (closure_mono (by
    intro y hy
    obtain ⟨ι,fi,p,hp,hc,he⟩ := hy
    exact ⟨ι,fi,p,hp.trans size,hc,he⟩) proj)
  rw [C.contract_eq dis sz] at sy
  have z := pin_cross P a (tiny q (2*r)) (C.cut dis sz) x (by positivity) sy
  have hP : P.card ≤ 2*r := by
    have := P.card_le_univ
    rw [Fintype.card_coe] at this
    omega
  have m : 3*c*((2*r : ℕ) : ℝ) ≤ β*Iᶜ.card := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) r)]
  have et := absorb hn hc' (by push_cast; exact hl) hu m (leakage_small Q hP)
  rw [Nat.cast_mul,Nat.cast_ofNat] at et
  have bound := z.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right et (mass_nn _)) (mass_nn _))
  exact ⟨bound,residual (by positivity) bound⟩

end HalfCode
end Candidate
