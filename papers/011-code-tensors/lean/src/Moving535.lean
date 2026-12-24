import OverlapWords
import StationaryGap
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  {I : Finset R} {n r t : ℕ}

def MovingBound (A : Type) [Fintype A] (t s K : ℕ) (p : ℝ) :=
  ∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = 2*t →
    ∀ x : ArrayOn L A, x ∈ closure {x | Arithmetic s K x} → PartialCap t x (p * mass x)

namespace HalfCode
variable (M : HalfCode R A r)
theorem moving_overlap (hi : I.card+t=r) (ht : 1 ≤ t)
    {s K : ℕ} {p : ℝ} (hp : 0 ≤ p) (h : MovingBound A t (3^I.card*s) K p)
    (u : I → A → ℂ) (unit : ∀ i, mass (u i)=1)
    (x : ArrayOn ↥Iᶜ A) (hx : x ∈ closure {x | Arithmetic s K x}) :
    overlap (M.contract I (pure u)) x ^ 2 ≤ productLoss (Fintype.card A) (2*t) I.card * p * mass x := by
  obtain ⟨F⟩ := layout_exists M.size hi (I := I) rfl ht
  have E : F.L.card = 2*t := by have H := F.valid.size; omega
  have cap : RowCap t (F.splitArray x) p := fun z =>
    h ↥F.L (by rw [Fintype.card_coe,E]) _ (F.split_cost x z hx)
  have he (i) (hi : i ∈ I) : mass (spread u i) = 1 := by
    rw [spread,dif_pos hi]; exact unit _
  have B := M.product_bound F.valid hi rfl _ he _ hp cap
  rw [F.split_mass,E] at B
  exact (pow_le_pow_left₀ (overlap_nn _ _) (M.overlap_words F u x) 2).trans B

theorem finite535 [Nonempty A] (hi : I.card+t=r) (ht : 1 ≤ t)
    {s K : ℕ} {p ε : ℝ} (hp : 0 ≤ p) (h : MovingBound A t (3^I.card*s) K p)
    (loss : productLoss (Fintype.card A) (2*t) I.card * p ≤ ε * (Fintype.card A : ℝ)^t)
    (u : I → A → ℂ) (x : ArrayOn ↥Iᶜ A) (hx : x ∈ closure {x | Arithmetic s K x}) :
    overlap (M.contract I (pure u)) x ^ 2 ≤ ε * mass (M.contract I (pure u)) * mass x := by
  apply (M.exact_arithmetic_statement (I := I) (by omega) s K ε).mp _ u x hx
  intro v hv w y hw _ hy hmem
  have E := M.moving_overlap hi ht hp h v hv y hmem
  rw [hy,mul_one] at E
  let a := Real.sqrt ((Fintype.card A : ℝ)^t)
  have ha : 0 < a := by unfold a; positivity
  have H : overlap w y = overlap (M.contract I (pure v)) y / a := by
    unfold overlap
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [hw,show r-I.card = t by omega,div_mul_eq_mul_div]
  rw [H,div_pow,div_le_iff₀ (pow_pos ha _),show a^2 = _ from Real.sq_sqrt (by positivity)]
  exact E.trans loss
end HalfCode
end Candidate
