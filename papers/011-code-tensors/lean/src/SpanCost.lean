import Combinations
import Normalize
import Mathlib.Topology.ContinuousOn
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {R A V : Type} [Fintype R] [Fintype V] {s K : ℕ}

def individual (R A : Type) [Fintype R] (s : ℕ) : Set (ArrayOn R A) :=
  {x | ∃ p : Poly (R × A), Costs s p ∧ x = measured p}

theorem mix_cost (size : Fintype.card V ≤ K) (x : V → ArrayOn R A)
    (hx : ∀ i, x i ∈ individual R A s) (c : V → ℂ) : Arithmetic s K (mix x c) := by
  unfold individual at hx
  simp only [Set.mem_setOf_eq] at hx
  choose p hp h using hx
  refine ⟨V,inferInstance,fun i => c i • p i,size,fun i => scale_cost _ (hp i),?_⟩
  intro a
  exact sum_congr rfl fun i _ => by simp [h i,measured,coeff_smul]

theorem mix_closure (size : Fintype.card V ≤ K) (x : V → ArrayOn R A)
    (hx : ∀ i, x i ∈ closure (individual R A s)) (c : V → ℂ) :
    mix x c ∈ closure {z | Arithmetic s K z} := by
  let D := Set.pi (Set.univ : Set V) (fun _ => individual R A s)
  have H : Set.MapsTo (fun y => mix y c) D {z | Arithmetic s K z} :=
    fun y hy => mix_cost size y (fun i => hy i (Set.mem_univ _)) c
  have E : x ∈ closure D := mem_closure_pi.mpr (fun i _ => hx i)
  apply H.closure _ E
  apply continuous_pi
  intro a
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul
    ((continuous_apply a).comp (continuous_apply i)))

end Candidate
