import WeightedSwitch
import SignWord
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} {r : ℕ}

def joinCols {n : ℕ} (D : Finset (R → A)) (x : Fin n → ↥D) : R → Fin n → A :=
  fun i b => (x b).val i

def repeated (D : Finset (R → A)) (n : ℕ) :=
  univ.image (joinCols (n := n) D)

def tensorEntries (x : (R → A) → ℂ) (n : ℕ) (u : R → Fin n → A) :=
  ∏ b, x (fun i => u i b)

theorem power_separates (D : Finset (R → A)) (h : Separates r (fun x : ↥D => x.val))
    (n : ℕ) : Separates r (fun x : ↥(repeated D n) => x.val) := by
  intro S hs i j hij
  obtain ⟨a,_,ha⟩ := mem_image.mp i.property
  obtain ⟨b,_,hb⟩ := mem_image.mp j.property
  apply Subtype.ext
  rw [← ha,← hb]
  apply congrArg (joinCols D)
  funext k
  apply h S hs
  intro v hv
  have E := hij v hv
  dsimp only at E
  rw [← ha,← hb] at E
  exact congrFun E k

theorem repeated_sum (D : Finset (R → A)) (x : (R → A) → ℂ) (n : ℕ) :
    ∑ y ∈ repeated D n, ‖tensorEntries x n y‖ = (∑ y ∈ D, ‖x y‖)^n := by
  have hi : Function.Injective (joinCols (n := n) D) := by
    intro a b e
    funext j
    exact Subtype.ext (funext fun i => congrFun (congrFun e i) j)
  unfold repeated
  rw [sum_image hi.injOn]
  have E := Fintype.prod_sum (κ := fun _ : Fin n => ↥D)
    (fun (_ : Fin n) i => ‖x i.val‖)
  rw [prod_const,card_univ,Fintype.card_fin] at E
  rw [← sum_attach D]
  simpa only [tensorEntries,joinCols,norm_prod] using E.symm

end Candidate
