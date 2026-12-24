import OneLevel
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A B V T : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T] {r : ℕ}

omit [DecidableEq V] [DecidableEq R] [Fintype R] [Fintype A] in
theorem marginal.restrict {u : V → R → A} {w : V → ℝ} {m : ℝ} (H : marginal r u w m)
    (U : Finset V) :
    marginal r (fun i : ↥U => u i.val) (fun i => w i.val) m := by
  intro i S hs
  rw [sum_filter]
  apply le_trans _ (H i.val S hs)
  rw [sum_filter]
  let f (j : V) := if readRows S (u i.val) = readRows S (u j) then w j ^ 2 else 0
  change ∑ j : ↥U, f j.val ≤ ∑ j, f j
  rw [sum_coe_sort]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro j _ _
  unfold f
  split <;> positivity

theorem levels (sz : Fintype.card R = 2*r) (u : V → R → A) (lab : V → B)
    (unique : ∀ i j, share r u i j → lab i = lab j → i=j)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 ≤ p) (w : V → ℝ)
    (H : marginal r u w m) (tag : V → T) (val : T → ℝ) (hw : ∀ i, w i = val (tag i))
    (x : (R → A) × B → ℂ) (cap : AuxCap r x p) :
    (∑ i, w i * ‖x (u i, lab i)‖)^2 ≤ (Fintype.card T : ℝ)^2 *
      (64 * (Fintype.card (Finset R) : ℝ) * m * p * mass x) := by
  let U (t : T) := univ.filter (fun i => tag i = t)
  let f (i : V) := w i * ‖x (u i,lab i)‖
  let K := 64 * (Fintype.card (Finset R) : ℝ) * m * p * mass x
  have E (t : T) : (∑ i ∈ U t, f i)^2 ≤ K := by
    have e (i : ↥(U t)) : w i.val = val t := by rw [hw,(mem_filter.mp i.property).2]
    have L := H.restrict (U t)
    rw [show (fun i : ↥(U t) => w i.val) = (fun _ => val t) from funext e] at L
    rw [← sum_coe_sort]
    unfold f
    simp_rw [e]
    exact one_level sz (fun i : ↥(U t) => u i.val) (fun i => lab i.val)
      (fun i j he hl => Subtype.ext (unique _ _ he hl)) hm hp _ L x cap
  have S := sum_squared (fun t => ∑ i ∈ U t, f i)
  rw [show (∑ t, ∑ i ∈ U t, f i) = ∑ i, f i from sum_fiberwise univ tag f] at S
  apply S.trans
  have F := sum_le_sum (s := univ) (fun t _ => E t)
  rw [sum_const,card_univ,nsmul_eq_mul] at F
  rw [sq (Fintype.card T : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left F (Nat.cast_nonneg _)

end Candidate
