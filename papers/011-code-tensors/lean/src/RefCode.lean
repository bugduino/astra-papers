import WeightedSwitch
import CodeFamily
noncomputable section
namespace Candidate
open Finset Polynomial
open scoped Classical
variable {R K : Type} [Fintype R] [Fintype K] [Field K] [DecidableEq R]
variable {r : ℕ}

def additiveReference (nodes : R ↪ K) (h : Fintype.card R = 2*r) : LinearHalf R K r where
  toHalfCode := evaluationCode nodes h
  zero := by
    refine (mem_evaluations _ _).mpr ⟨0,?_,?_⟩
    · rw [degree_zero]; exact WithBot.bot_lt_coe _
    · simp
  sub := by
    intro x y hx hy
    obtain ⟨f,hf,hw⟩ := (mem_evaluations _ _).mp hx
    obtain ⟨g,hg,hz⟩ := (mem_evaluations _ _).mp hy
    exact (mem_evaluations _ _).mpr
      ⟨f-g,(degree_sub_le _ _).trans_lt (max_lt hf hg),fun i => by simp [hw,hz]⟩

/-- Only the reference uses the field. The desired partial support need not
be additive, or even be a product across copies. -/
theorem power_pack {h t : ℕ} (hh : 0 < h) (ht : t ≤ Nat.sqrt h) {B : Type}
    [Fintype B] [DecidableEq B] (D : Finset (Fin (2*t) → B → Fin (2^(2*h))))
    (H : Separates t (fun x : ↥D => x.val))
    (w : (Fin (2*t) → B → Fin (2^(2*h))) → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ C : HalfCode (Fin (2*t)) (B → Fin (2^(2*h))) t,
      ∑ x ∈ D, w x ≤ packingLoss (Fin (2*t)) (Fin (2^(2*h))) * ∑ x ∈ C.words, w x := by
  letI : Field (Fin (2^(2*h))) := alphabetField hh
  letI : AddCommGroup (Fin (2^(2*h))) := (alphabetField hh).toRing.toAddCommGroup
  let nodes := (Fin.castLEEmb (Nat.mul_le_mul_left 2 ht)).trans (nodesFor h)
  exact (additiveReference nodes (Fintype.card_fin _)).pack D H w hw

end Candidate
