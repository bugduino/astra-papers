import StationaryCopies
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A B V : Type} [Fintype R] [DecidableEq R] [Fintype A]
  [Fintype B] [Fintype V] {n : ℕ}

def auxTensor (x : (R → A) × B → ℂ) (n : ℕ) (y : (R → Fin n → A) × (Fin n → B)) :=
  ∏ b, x (fun i => y.1 i b, y.2 b)

def unpack (n : ℕ) : (Fin n → (R → A) × B) ≃ ((R → Fin n → A) × (Fin n → B)) where
  toFun z := (fun i b => (z b).1 i, fun b => (z b).2)
  invFun y := fun b => (fun i => y.1 i b,y.2 b)
  left_inv _ := rfl
  right_inv _ := rfl

theorem auxTensor_mass (x : (R → A) × B → ℂ) (n : ℕ) :
    mass (auxTensor x n) = (mass x)^n := by
  have E := Fintype.prod_sum (κ := fun _ : Fin n => (R → A) × B)
    (fun (_ : Fin n) i => ‖x i‖^2)
  rw [prod_const,card_univ,Fintype.card_fin] at E
  unfold mass
  rw [← Equiv.sum_comp (unpack n),E]
  apply sum_congr rfl
  intro i _
  simp [auxTensor,unpack,norm_prod,prod_pow]

omit [Fintype R] [DecidableEq R] [Fintype A] [Fintype B] in
theorem auxTensor_overlap (u : V → R → A) (lab : V → B) (w : V → ℝ)
    (x : (R → A) × B → ℂ) (n : ℕ) :
    ∑ i : Fin n → V, wtCopies w i * ‖auxTensor x n (wordCopies u i,lab ∘ i)‖ =
    (∑ i, w i * ‖x (u i,lab i)‖)^n := by
  have E := Fintype.prod_sum (κ := fun _ : Fin n => V)
    (fun (_ : Fin n) i => w i * ‖x (u i,lab i)‖)
  rw [prod_const,card_univ,Fintype.card_fin] at E
  rw [E]
  simp only [wtCopies,auxTensor,wordCopies,Function.comp_apply,prod_mul_distrib,norm_prod]

end Candidate
