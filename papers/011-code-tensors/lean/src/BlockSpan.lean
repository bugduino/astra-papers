import ReadingSpace
import SpanCost
import CutCount
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A V : Type} [Fintype R] [DecidableEq R] [Fintype V] {s K D : ℕ}

def blockSpan (cap : Finset R → ℕ)
    (b : ∀ S : Finset R, Fin (cap S) → ArrayOn ↥S A) : Submodule ℂ (ArrayOn R A) where
  carrier := {x | ∃ z : ∀ S : Finset R, Fin (cap S) → ArrayOn ↥Sᶜ A, ∀ a,
    x a = ∑ S ∈ univ.filter Proper, ∑ i, b S i (readRows S a) * z S i (readRows Sᶜ a)}
  zero_mem' := ⟨0,fun _ => by simp⟩
  add_mem' := by
    rintro u v ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨z+w,fun a => by simp [hz a,hw a,mul_add,sum_add_distrib]⟩
  smul_mem' := by
    rintro c u ⟨z,hz⟩
    refine ⟨c • z,fun a => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,hz a,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem block_per_cut (cap : Finset R → ℕ)
    (b : ∀ S : Finset R, Fin (cap S) → ArrayOn ↥S A)
    {x : ArrayOn R A} (h : x ∈ blockSpan cap b) : PerCut cap x := by
  obtain ⟨z,hz⟩ := h
  exact ⟨fun S i a => b S i (readRows S a) * z S i (readRows Sᶜ a),
    fun S i => ⟨b S i,z S i,fun _ => rfl⟩,hz⟩

omit [DecidableEq R] in
theorem add_span (x : V → ArrayOn R A)
    (hx : ∀ i, x i ∈ closure (individual R A s))
    (size : Fintype.card V ≤ K) {U : ArrayOn R A → Prop} (W : Submodule ℂ (ArrayOn R A))
    (hw : ∀ z ∈ W, U z) {y : ArrayOn R A} (hy : y ∈ generated x ⊔ W) :
    y ∈ closure (Joined s K U) := by
  obtain ⟨_,⟨c,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  have H : Set.MapsTo (fun a => a+z) {a | Arithmetic s K a} (Joined s K U) :=
    fun a ha => ⟨a,z,ha,hw _ hz,rfl⟩
  exact H.closure (continuous_id.add continuous_const) (mix_closure size x hx c)

theorem joint_span (x : V → ArrayOn R A)
    (hx : ∀ i, x i ∈ closure (individual R A s))
    (size : Fintype.card V ≤ K) (cap : Finset R → ℕ)
    (b : ∀ S : Finset R, Fin (cap S) → ArrayOn ↥S A)
    (total : ∑ S ∈ univ.filter Proper, cap S ≤ D)
    {y : ArrayOn R A} (hy : y ∈ generated x ⊔ blockSpan cap b) :
    y ∈ closure (Joined s K (Partitions D)) :=
  add_span x hx size _ (fun _ hz => (block_per_cut cap b hz).total total) hy

end Candidate
