import ColorBudget
import ProductProbe
import Density

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {I L : Finset R}
  {n r t : ℕ} {J : Fin n ↪ R}

def RowCap (t : ℕ) (x : (↥L → A) × (Fin n → A) → ℂ) (p : ℝ) :=
  ∀ z, PartialCap t (rowTest x z) (p * mass (rowTest x z))

def selectCost (m n : ℕ) : ℝ := (2 * (2 * (2^m * 2^n) + 2))^2

namespace HalfCode
variable (M : HalfCode R A r)
theorem product_colors (s : Remaining I L J r)
    (hr : n+t=r) (hn : I.card = n) (S : R → Finset A)
    {θ p : ℝ} (pos : 0 < θ) (one : ∏ i ∈ I, θ * (S i).card ≤ 1)
    (x : (↥L → A) × (Fin n → A) → ℂ) (cap : RowCap t x p)
    (c : ℕ) (hc : 0 < c) (low : 1 ≤ θ*c) :
    (∑ i : ↥(M.subsetWords I S), ‖x (M.read L i.val,i.val.val ∘ J)‖)^2 ≤
      selectCost L.card n * (c:ℝ)^n * p * mass x := by
  let V := M.subsetWords I S
  let u := fun i : ↥V => M.read L i.val
  let lab := fun i : ↥V => i.val.val ∘ J
  let P := FlatProbe.allPhases A
  letI : Nonempty (Fin c) := ⟨⟨0,hc⟩⟩
  have B : 1 ≤ θ * Fintype.card (Fin c) := by simpa using low
  have sz : Fintype.card ↥L = 2*t := by
    have := s.size; rw [Fintype.card_coe]; omega
  have E := pool_degree (2^L.card * 2^n) (P.tensor n) x u lab (share t u)
    (share_symm t u) (fun f : Fin n → A → Fin c => paint f)
    (paint_avg lab _ pos B (M.subset_cost s hr hn S pos.le one))
    (p := p) (by
      intro f k ω T good
      unfold paint
      rw [pool_byRow]
      exact (cap _).indexed sz u T good)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at E
  push_cast at E
  exact E

end HalfCode
end Candidate
