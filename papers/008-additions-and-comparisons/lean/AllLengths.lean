import Storage
namespace Astra.Scales
noncomputable section
open Classical Finset
variable {L N n : ℕ}

def chosen (N : ℕ) := Nat.findGreatest (fun j => cutoff j ≤ N) (Nat.log 2 N)
def threshold := cutoff (2^51)

lemma chosen_large (h : threshold ≤ N) : 2^51 ≤ chosen N := by
  have ht := (cutoff_lower (show 0 < 2^51 by positivity)).trans h
  exact Nat.le_findGreatest (P:=fun j => cutoff j ≤ N)
    (Nat.le_log_of_pow_le (by decide) ht) h

lemma chosen_pos (h : threshold ≤ N) : 0 < chosen N :=
  lt_of_lt_of_le (by positivity) (chosen_large h)

lemma chosen_fits (h : threshold ≤ N) : cutoff (chosen N) ≤ N := by
  apply Nat.findGreatest_spec (P:=fun j => cutoff j ≤ N) (m:=2^51)
  · exact Nat.le_log_of_pow_le (by decide) ((cutoff_lower (by positivity)).trans h)
  · exact h

lemma chosen_next (_h : threshold ≤ N) : N < cutoff (chosen N + 1) := by
  by_contra! hh
  have hc := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((cutoff_lower (show 0 < chosen N + 1 by omega)).trans hh)
  exact Nat.findGreatest_is_greatest (P:=fun j => cutoff j ≤ N)
    (Nat.lt_succ_self (chosen N)) hc hh

def Rate (N n : ℕ) : Prop :=
  N^4 ≤ (2^103 * n * (Nat.log 2 N)^3)^3

theorem rate (h : threshold ≤ N)
    (hn : ell (chosen N) (2^chosen N) * u (chosen N) (2^chosen N) ≤ n) :
    Rate N n := by
  let L := chosen N
  let T := 2^L
  have hc : N ≤ 2^25 * side L T ^ 3 :=
    ((chosen_next h).le.trans (cutoff_step (chosen_pos h))).trans
      (by unfold cutoff; change 2^18 * (128*side L T^3) ≤ _; exact le_of_eq (by ring))
  have hl : L ≤ Nat.log 2 N := Nat.findGreatest_le _
  have he : side L T ^ 4 = 2^69 * (ell L T * u L T) * L^3 := by
    unfold side ell u
    ring
  unfold Rate
  calc
    _ ≤ (2^25 * side L T ^ 3)^4 := Nat.pow_le_pow_left hc _
    _ = 2^100 * (side L T ^ 4)^3 := by ring
    _ ≤ 2^102 * (2^69 * n * (Nat.log 2 N)^3)^3 := by
      rw [he]
      exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) (Nat.pow_le_pow_left hl _)) _)
    _ = _ := by ring

def layout (h : threshold ≤ N) := param (chosen N) (2^chosen N) (chosen_pos h) (by positivity)

theorem fits (h : threshold ≤ N) : (layout h).Fits (chosen N) :=
  fields_fit _ _ (chosen_large h) rfl

theorem half (h : threshold ≤ N) : 2 * (layout h).length (chosen N) ≤ N := by
  refine (Nat.mul_le_mul_left 2 (storage (chosen_pos h) (show 0 < 2^chosen N by positivity))).trans ?_
  rw [← mul_assoc]
  exact chosen_fits h

theorem room (h : threshold ≤ N) : (layout h).length (chosen N) ≤ N := by
  have := half h
  omega

abbrev Tail := (m : ℕ) → Bits m → Prop
def family (side : Tail) (N : ℕ) : Finset (V (Fin N)) :=
  if h : threshold ≤ N then Layout.language (fits h) (room h) (side _)
  else {word (fun _ => false)}

theorem binary (side : Tail) (N : ℕ) : Binary (family side N) := by
  rw [family]
  split
  · exact Layout.language_binary _ _ _
  · intro y hy i
    rw [mem_singleton.mp hy]
    simp [word]

variable {side : Tail} {A : Set (Fn (Fin N))} {f a : Fn (Fin N)} {K : ℝ}

theorem hard (h : threshold ≤ N) (ok : ∀ m, ∃ x, side m x) :
    Nonempty (HardFace (family side N) (Layout.tableIx (room h))
      (g (chosen N) (2^chosen N)) (ell (chosen N) (2^chosen N))
      (3*(layout h).k) (u (chosen N) (2^chosen N))) := by
  refine (feasible (chosen_pos h) (show 0 < 2^chosen N by positivity)
    (chosen_large h) rfl).hard (binary _ _) (pins:=Layout.fieldIx (room h)) ?_
  rw [family,dif_pos h]
  exact Layout.presents_language _ _ _ (ok _)

theorem additions (h : threshold ≤ N) (ok : ∀ m, ∃ x, side m x)
    (hc : Positive (Fin N) n A) (hout : f ∈ A)
    (ha : Approximates (family side N) K f) : Rate N n :=
  rate h (positive_lower (hard h ok).some (binary _ _) hc hout ha)

theorem rectifiers (h : threshold ≤ N) (ok : ∀ m, ∃ x, side m x)
    (hc : Signed (Fin N) n A) (hout : f ∈ A)
    (hs : Supports (family side N) a) (err : ∀ x, |a x - f x| ≤ K) : Rate N n :=
  rate h (signed_bounded_error (hard h ok).some hc hout hs err)

theorem exact_signed (h : threshold ≤ N) (ok : ∀ m, ∃ x, side m x)
    (hc : Signed (Fin N) n A) (hout : f ∈ A)
    (hs : Supports (family side N) f) : Rate N n :=
  rate h (signed_lower (hard h ok).some hc hout hs)

#print axioms additions
#print axioms rectifiers
#print axioms exact_signed
end
end Astra.Scales
