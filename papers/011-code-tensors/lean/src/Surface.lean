import External
import TileGrid
noncomputable section
namespace Candidate.Row.Net
open Finset
open scoped Classical
variable {I A T V X Y : Type} [Fintype I] [DecidableEq I]
  (L : T → I → V) (f : T → X → I → A) (g : V → Y → I → A) (D : Finset I)

variable [Fintype V] [Fintype T]

instance : Fintype (Outside L) := by unfold Outside; infer_instance

instance : Fintype (Inputs L D) := by unfold Inputs; infer_instance

def exposed : Inputs L D ≃ (Σ j : ↥Dᶜ, {v : V // Boundary L v j.val}) where
  toFun p := ⟨⟨p.val.val.2,p.property⟩,p.val.val.1,p.val.property⟩
  invFun j := ⟨⟨(j.2.val,j.1.val),j.2.property⟩,j.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype I] [DecidableEq I] in
theorem outside_count (hl : ∀ i, Function.Injective (fun t => L t i)) (j : I) :
    Fintype.card {v : V // Boundary L v j} = Fintype.card V - Fintype.card T := by
  let e : T ≃ {v : V // ∃ t, L t j = v} := Equiv.ofInjective (fun t => L t j) (hl j)
  unfold Boundary
  rw [Fintype.card_subtype_compl,← Fintype.card_congr e]

theorem input_count (hl : ∀ i, Function.Injective (fun t => L t i)) :
    Fintype.card (Inputs L D) = (Fintype.card V - Fintype.card T) * (Fintype.card I - D.card) := by
  rw [Fintype.card_congr (exposed L D),Fintype.card_sigma]
  simp [outside_count L hl,card_compl,mul_comm]

theorem box_count (m : ℕ) :
    Fintype.card (Inputs (edge (I:=I) (m:=m)) D) =
      ((m+1)^Fintype.card I - m^Fintype.card I) * (Fintype.card I - D.card) := by
  rw [input_count _ _ edge_inj]
  simp [Fintype.card_fun]

end Candidate.Row.Net
