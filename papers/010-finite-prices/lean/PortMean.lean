import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Astra.Walk
noncomputable section
open Classical Finset
variable {I J : Type} [Fintype I] [Fintype J]

def av (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I
def energy (f : I → ℝ) : ℝ := av (fun i => (f i)^2)

lemma add (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp only [av,sum_add_distrib,add_div]
lemma sub (f g : I → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp only [av,sum_sub_distrib,sub_div]
lemma scale (c : ℝ) (f : I → ℝ) : av (fun i => c*f i) = c*av f := by
  simp only [av,← mul_sum,mul_div_assoc]
lemma change (e : I ≃ J) (f : J → ℝ) : av (fun i => f (e i)) = av f := by
  unfold av
  rw [Fintype.card_congr e,Equiv.sum_comp]
lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)
lemma prod (f : I × J → ℝ) : av f = av (fun i => av (fun j => f (i,j))) := by
  simp only [av,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,div_eq_mul_inv,← sum_mul]
  rw [mul_inv,← mul_assoc,mul_right_comm]
lemma swap (f : I → J → ℝ) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) := by
  simp only [av,div_eq_mul_inv,← sum_mul]
  rw [sum_comm,mul_right_comm]
lemma nn (f : I → ℝ) : 0 ≤ energy f := by unfold energy av; positivity
lemma add_bound (f g : I → ℝ) :
    energy (fun i => f i + g i) ≤ 2*energy f + 2*energy g := by
  unfold energy
  rw [← scale,← scale,← add]
  exact avg_mono fun i => by dsimp; nlinarith [sq_nonneg (f i - g i)]

variable [Nonempty I]
@[simp] lemma const (c : ℝ) : av (fun _ : I => c) = c := by
  simp only [av,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)
lemma center (f : I → ℝ) : energy (fun i => f i-av f) = energy f - (av f)^2 := by
  unfold energy
  simp only [show ∀ i, (f i-av f)^2 = (f i)^2 - (2*av f)*f i+(av f)^2 from fun i => by ring,
    add,sub,scale,const]
  ring
lemma contraction (f : I → ℝ) : (av f)^2 ≤ energy f := by
  have h := nn (fun i => f i-av f)
  rw [center] at h
  linarith
omit [Nonempty I] in
lemma energy_prod (f : I × J → ℝ) :
    energy f = av (fun i => energy (fun j => f (i,j))) := prod _
lemma reduce [Nonempty J] (f : I × J → ℝ) :
    energy (fun i => av (fun j => f (i,j))) ≤ energy f := by
  rw [energy_prod]
  exact avg_mono fun i => contraction _
end
end Astra.Walk
