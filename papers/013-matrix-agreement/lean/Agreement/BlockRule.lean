import Agreement.Channels
import Mathlib.Data.Matrix.Composition

namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F V : Type} [Field F] [Ring V] [Algebra F V] {n t : ℕ}

abbrev Place (n : ℕ) := Fin n × Fin n
def atom (F : Type) [Field F] (u : Place n) : Mat F n :=
  Matrix.of fun i j => if (i,j) = u then 1 else 0
def entry (A : Mat V n) (u : Place n) := A u.1 u.2

def liftForm (l : Mat F n →ₗ[F] F) (A : Mat V n) : V :=
  ∑ i : Place n, l (atom F i) • entry A i

def joinBlock (z : Fin t → Mat F n) (T : Fin t → V) : Mat V n :=
  Matrix.of fun i j => ∑ k, z k i j • T k

def blockDecoder (z : Fin t → Mat F n) : (Fin t → V) →ₗ[F] Mat V n where
  toFun := joinBlock z
  map_add' := by
    intro x y
    ext i j
    simp [joinBlock,smul_add,sum_add_distrib]
  map_smul' := by
    intro c x
    ext i j
    simp only [joinBlock,Matrix.of_apply,Pi.smul_apply,RingHom.id_apply,Matrix.smul_apply,Finset.smul_sum]
    exact sum_congr rfl fun k _ => smul_comm _ _ _

theorem block_units (F : Type) [Field F] [Algebra F V] (A B : Mat V n) (i j : Fin n) :
    (∑ u : Place n, ∑ v : Place n,
      (atom F u * atom F v) i j • (entry A u * entry B v)) = (A*B) i j := by
  simp only [Matrix.mul_apply,Finset.sum_smul]
  rw [show (∑ u : Place n, ∑ v : Place n, ∑ k : Fin n,
      (atom F u i k * atom F v k j) • (entry A u * entry B v)) =
    ∑ k : Fin n, ∑ u : Place n, ∑ v : Place n,
      (atom F u i k * atom F v k j) • (entry A u * entry B v) by
        conv_lhs =>
          arg 2
          ext u
          rw [sum_comm]
        rw [sum_comm]]
  apply sum_congr rfl
  intro k _
  simp [atom,entry,ite_mul,mul_ite,ite_smul]

theorem lift_product (l m : Fin t → (Mat F n →ₗ[F] F)) (z : Fin t → Mat F n)
    (eq : ∀ X Y, X*Y = ∑ k, (l k X * m k Y) • z k) (A B : Mat V n) :
    blockDecoder z (fun k => liftForm (l k) A * liftForm (m k) B) = A*B := by
  ext i j
  change (∑ k, z k i j • (liftForm (l k) A * liftForm (m k) B)) = _
  rw [← block_units F A B i j]
  simp only [liftForm,sum_mul]
  simp only [mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [eq (atom F u) (atom F v),Matrix.sum_apply,Finset.sum_smul]
  apply sum_congr rfl
  intro k _
  rw [Matrix.smul_apply,smul_eq_mul]
  congr 1
  ring

/-- At the rank of the block indices, a fixed linear decoder works for
matrices of arbitrary blocks, including noncommuting square blocks. -/
theorem exact_blocks (F V : Type) [Field F] [Ring V] [Algebra F V] (n : ℕ) :
    ∃ (A B : Fin (ordinaryRank F n) → Mat V n → V)
      (L : (Fin (ordinaryRank F n) → V) →ₗ[F] Mat V n),
      ∀ X Y, L (fun k => A k X * B k Y) = X*Y := by
  obtain ⟨l,m,z,h⟩ := exact_at_rank F n
  exact ⟨fun i => liftForm (l i),fun i => liftForm (m i),blockDecoder z,lift_product l m z h⟩
end
end Agreement
