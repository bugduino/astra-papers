import Fork
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {A S T P Q : Type} [AddCommGroup A] [AddCommGroup S] [AddCommGroup T]
  [AddCommGroup P] [AddCommGroup Q]

def eitherHeight (h k a : ℝ) :=
  max (max (min h a) (min k (-a))) (min a (-a))

def clipped (x u : ℝ) := max (-u) (min x u)

theorem switch_eq (h k a : ℝ) :
    eitherHeight h k a = clipped h (max a 0) + clipped k (max (-a) 0) := by
  have E (w : ℝ) : clipped w 0 = 0 := by
    rw [clipped,neg_zero,max_eq_left (min_le_right _ _)]
  rcases le_total 0 a with ha|ha
  · have H : -a ≤ 0 := neg_nonpos.mpr ha
    rw [eitherHeight,min_eq_right (H.trans ha),max_assoc,
      max_eq_right (min_le_right k (-a)),max_eq_left ha,max_eq_right H,E,
      add_zero,clipped,max_comm]
  · have H := neg_nonneg.mpr ha
    rw [eitherHeight,min_eq_left (ha.trans H),max_comm (min h a),
      max_assoc,max_eq_right (min_le_right h a),max_eq_right ha,max_eq_left H,
      E,zero_add,clipped,neg_neg,max_comm]

theorem switch_event (h k a : ℝ) :
    0 < eitherHeight h k a ↔ (0 < a ∧ 0 < h) ∨ (a < 0 ∧ 0 < k) := by
  simp only [eitherHeight,lt_max_iff,lt_min_iff,neg_pos]
  have no : ¬(0 < a ∧ a < 0) := fun H => (not_lt.mpr H.1.le) H.2
  simp only [no,or_false,and_comm]

variable {U V D E : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup D] [AddCommGroup E]
variable (H : Scheme A S P) (K : Scheme A T Q) (B : Scheme A U D) (N : Scheme A V E)

/-- Repeated occurrences of the same height use independent seed slots. -/
def switched :=
  ((H.splitLetter B).copy (K.splitLetter N)).copy (B.splitLetter N)

theorem switched_height (h : N.height = -B.height) :
    (switched H K B N).height =
      clipped H.height (max B.height 0) + clipped K.height (max (-B.height) 0) := by
  rw [← switch_eq]
  change max (max (min H.height B.height) (min K.height N.height))
    (min B.height N.height) = _
  rw [h]; rfl

end Candidate.Row
