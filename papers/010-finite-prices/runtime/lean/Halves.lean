import WalkClock
import ForkRun
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
set_option maxRecDepth 4096
lemma cubeKey {a : ℕ} (x : Cube a) :
    Radix.key _ x = ∑ j : Fin a, 2^(a-(j.val+1))*Radix.key _ (x j) := by
  rw [sumCode]; rfl

lemma concatKey (a b : ℕ) (x : Cube (a+b)) :
    Radix.key _ x = Radix.key _ (Walk.parts a b x) := by
  rw [pairCode,cubeKey,cubeKey,cubeKey,Fin.sum_univ_add,
    show Radix.size (Cube b) = 2^b from (rsize _).trans (cube_card _),add_comm _ ((2:ℕ)^b * _),
    Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [←mul_assoc,←pow_add]
    have w : (Walk.parts a b x).1 j = x (j.castAdd b) := rfl
    rw [w,show (j.castAdd b).val = j.val from rfl,show a+b-(j.val+1) = b+(a-(j.val+1)) by omega]
  · apply sum_congr rfl
    intro j _
    have w : (Walk.parts a b x).2 j = x (Fin.natAdd a j) := rfl
    rw [w,show (Fin.natAdd a j).val = a+j.val from rfl,show a+b-(a+j.val+1) = b-(j.val+1) by omega]

lemma halfKey {n : ℕ} (x : Cube (Walk.bits (n+1))) :
    Radix.key _ x = Radix.key _ (Walk.halve n x) := by
  have t := concatKey (Walk.bits n + Walk.bits n) 184 x
  rw [pairCode,concatKey (Walk.bits n) (Walk.bits n)] at t
  exact t

lemma unhalfKey {n : ℕ} (x : (Cube (Walk.bits n) × Cube (Walk.bits n)) × State) :
    Radix.key _ ((Walk.halve n).symm x) = Radix.key _ x := by
  rw [halfKey,Equiv.apply_symm_apply]
#print axioms halfKey
end
end PriceTime
