import MeanPack
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {B C V : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

def hits (C : Type) [Fintype C] [DecidableEq C] (a b : B) :=
  univ.filter (fun f : B → C => f a = f b)

/-- A coloring with the two labels identified, together with a spare
color, can be encoded reversibly by one unrestricted coloring. -/
theorem hit_count {a b : B} (h : a ≠ b) :
    (hits C a b).card * Fintype.card C ≤ Fintype.card (B → C) := by
  let f (z : ↥(hits C a b) × C) := Function.update z.1.val b z.2
  have H (z : ↥(hits C a b) × C) : Function.update (f z) b (f z a) = z.1.val := by
    have e := (mem_filter.mp z.1.property).2
    simp [f,h,e]
  have inj : Function.Injective f := by
    intro x y he
    apply Prod.ext
    · exact Subtype.ext (by rw [← H x,he,H])
    · simpa [f] using congrFun he b
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f inj

variable [Fintype V] [DecidableEq V]

theorem colors_avg [Nonempty C] (lab : V → B) (e : V → V → Prop)
    (diff : ∀ i j, e i j → lab i = lab j → i=j)
    (degree : ∀ i, (neighbours e i).card ≤ Fintype.card C) (i : V) :
    ∑ f : B → C, (neighbours (fun j k => e j k ∧ f (lab j) = f (lab k)) i).card
      ≤ Fintype.card (B → C) * 1 := by
  have E : ∑ f : B → C, (neighbours (fun j k => e j k ∧ f (lab j) = f (lab k)) i).card =
      ∑ j ∈ neighbours e i, (hits C (lab i) (lab j)).card := by
    simp only [neighbours,hits,card_filter,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases h : j ≠ i ∧ e i j
    · simp [h.1,h.2]
    · simp [← and_assoc,h]
  rw [E,mul_one]
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := C))
  rw [sum_mul]
  have H := sum_le_sum (s := neighbours e i) (fun j hj => hit_count (C := C)
    (show lab i ≠ lab j from fun he =>
       (mem_filter.mp hj).2.1 (diff i j (mem_filter.mp hj).2.2 he).symm))
  rw [sum_const,smul_eq_mul,mul_comm] at H
  exact H.trans (Nat.mul_le_mul_left _ (degree i))

end Candidate
