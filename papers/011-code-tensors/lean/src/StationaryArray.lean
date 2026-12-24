import StationaryRate
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A B : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {r : ℕ}

/-- The two reference-array conditions of Stage 534. The inequality
also allows unnormalized arrays with a common marginal upper bound. -/
def unique_aux (r : ℕ) (v : (R → A) × B → ℂ) : Prop :=
  ∀ (S : Finset R), S.card = r → ∀ (b : B) (a c : R → A),
    v (a,b) ≠ 0 → v (c,b) ≠ 0 → readRows S a = readRows S c → a=c

def bounded_marginal (r : ℕ) (v : (R → A) × B → ℂ) (m : ℝ) : Prop :=
  ∀ (S : Finset R), S.card = r → ∀ a : S → A,
    ∑ y ∈ univ.filter (fun y : (R → A) × B => readRows S y.1 = a), ‖v y‖^2 ≤ m

variable [AddCommGroup A] (M : LinearHalf R A r)
include M

theorem LinearHalf.stationary_array (v x : (R → A) × B → ℂ)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (hu : unique_aux r v)
    (hf : bounded_marginal r v m) (cap : StationaryCap r x p) :
    overlap v x ^ 2 ≤ m * p * mass x := by
  let T := univ.filter (fun i => v i ≠ 0)
  let u (i : ↥T) := i.val.1
  let lab (i : ↥T) := i.val.2
  have E : overlap v x = ∑ i : ↥T, ‖v i.val‖ * ‖x (u i, lab i)‖ := by
    change _ = ∑ i : ↥T, ‖v i.val‖ * ‖x i.val‖
    rw [sum_coe_sort T (fun i => ‖v i‖ * ‖x i‖),overlap]
    symm
    apply sum_subset (subset_univ _)
    intro i hi h
    have e : v i = 0 := Classical.byContradiction fun a => h (mem_filter.mpr ⟨hi,a⟩)
    simp [e]
  rw [E]
  apply M.stationary_rate u lab _ hm hp (fun i => ‖v i.val‖) _ x cap
  · intro i j h e
    obtain ⟨S,hs,eq⟩ := h
    have hi : v (u i,lab i) ≠ 0 := (mem_filter.mp i.property).2
    have hj : v (u j,lab j) ≠ 0 := (mem_filter.mp j.property).2
    rw [← e] at hj
    exact Subtype.ext (Prod.ext (hu S hs (lab i) _ _ hi hj eq) e)
  · have H : marginal r (fun i : (R → A) × B => i.1) (fun i => ‖v i‖) m := by
      intro i S hs
      simpa only [eq_comm] using hf S hs (readRows S i.1)
    exact H.restrict T

end Candidate
