import ProductBasis
import Models
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V : Type} [Fintype R] [DecidableEq R] [DecidableEq A] [Fintype V] {r : ℕ}

def generated {X : Type} (u : V → X → ℂ) : Submodule ℂ (X → ℂ) where
  carrier := {x | ∃ c, x = mix u c}
  zero_mem' := ⟨0,funext fun x => by simp [mix]⟩
  add_mem' := by
    rintro a b ⟨c,rfl⟩ ⟨d,rfl⟩
    exact ⟨c+d,funext fun x => by simp [mix,add_mul,sum_add_distrib]⟩
  smul_mem' := by
    rintro a b ⟨c,rfl⟩
    exact ⟨a • c,funext fun x => by simp [mix,mul_sum,mul_assoc]⟩

def HalfCode.contractLinear (C : HalfCode R A r) (I : Finset R) :
    ArrayOn ↥I A →ₗ[ℂ] ArrayOn ↥Iᶜ A where
  toFun := C.contract I
  map_add' x y := by
    funext a
    simp only [HalfCode.contract,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    split <;> simp
  map_smul' c x := by
    funext a
    simp only [HalfCode.contract,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intro w _
    split <;> simp
end Candidate
