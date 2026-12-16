import Boost

/-! Only the tested entry is preserved. All other entries change one by one.
The observer's private coins can be fixed in each single-entry test. -/
namespace Iso
open Finset
noncomputable section

variable {X C U T R S : Type} {m b : ℕ}

def line (yes no : X → U) (x : Fin m → X) (i : Fin m) (k : ℕ) (j : Fin m) :=
  if j = i ∨ k ≤ j.val then yes (x j) else no (x j)

theorem line_change (yes no : X → U) (x : Fin m → X) {i j : Fin m}
    (hne : j ≠ i) (a : X) :
    line yes no (Function.update x j a) i j.val =
      Function.update (line yes no x i j.val) j (yes a) ∧
    line yes no (Function.update x j a) i (j.val+1) =
      Function.update (line yes no x i j.val) j (no a) := by
  constructor <;> funext k <;> by_cases he : k = j
  · subst k; simp [line]
  · simp [line, Function.update_of_ne he]
  · subst k; simp [line,hne]
  · simp only [line, Function.update_of_ne he]
    have hn : k.val ≠ j.val := fun h => he (Fin.ext h)
    simp only [show (j.val+1 ≤ k.val) = (j.val ≤ k.val) by apply propext; omega]

theorem line_skip (yes no : X → U) (x : Fin m → X) (i : Fin m) :
    line yes no x i i.val = line yes no x i (i.val+1) := by
  funext k
  by_cases he : k = i
  · simp [he, line]
  · have hn : k.val ≠ i.val := fun h => he (Fin.ext h)
    unfold line
    simp only [show (i.val+1 ≤ k.val) = (i.val ≤ k.val) by apply propext; omega]

variable (yes no : X → U) (tag : D R) (coins : D S)
  (run : (Fin m → U) → (Fin m → R) → S → T)
  (score : T → X → R → ℝ)
  (cost : C → X → ℝ)

/-- The hardwired test only requires the witness for a different entry. -/
def LocalTests : Prop :=
  ∀ (u : Fin m → U) (r : Fin m → R) (s : S) (j : Fin m) (a : X) (v : R),
    ∃ c, ∀ z, cost c z =
      score (run (Function.update u j (yes z)) r s) a v -
      score (run (Function.update u j (no z)) r s) a v

def trial (i : Fin m) (k : ℕ) (x : Fin m → X) (r : Fin m → R) (s : S) :=
  score (run (line yes no x i k) r s) (x i) (r i)

theorem each_move (p : D X) {η : ℝ} (hp : 0 ≤ η)
    (tiny : ∀ c, -2*η ≤ p.E (cost c))
    (localTest : LocalTests yes no run score cost)
    (r : Fin m → R) (s : S) (i j : Fin m) :
    (p.vec m).E (fun x => trial yes no run score i (j.val+1) x r s) ≤
    (p.vec m).E (fun x => trial yes no run score i j.val x r s) + 2*η := by
  by_cases h : j = i
  · subst j
    simp only [trial, line_skip yes no _ i]
    linarith
  rw [← sub_le_iff_le_add', ← D.sub, p.resample j]
  apply D.le
  intro x
  obtain ⟨c,hc⟩ := localTest (line yes no x i j.val) r s j (x i) (r i)
  have he (z : X) :
      trial yes no run score i (j.val+1) (Function.update x j z) r s -
      trial yes no run score i j.val (Function.update x j z) r s = -1 * cost c z := by
    obtain ⟨h0,h1⟩ := line_change yes no x h z
    unfold trial
    rw [h0,h1,Function.update_of_ne (Ne.symm h),hc]
    ring
  simp_rw [he, p.mul]
  linarith [tiny c]

theorem all_moves (p : D X) {η : ℝ} (hp : 0 ≤ η)
    (tiny : ∀ c, -2*η ≤ p.E (cost c))
    (localTest : LocalTests yes no run score cost)
    (r : Fin m → R) (s : S) (i : Fin m) (k : ℕ) (hk : k ≤ m) :
    (p.vec m).E (fun x => trial yes no run score i k x r s) ≤
    (p.vec m).E (fun x => trial yes no run score i 0 x r s) + k*(2*η) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := each_move yes no run score cost p hp tiny localTest r s i ⟨k,hk⟩
    simp only at h
    push_cast
    linarith [ih (by omega)]

theorem charge (p : D X) {η : ℝ} (hp : 0 ≤ η)
    (tiny : ∀ c, -2*η ≤ p.E (cost c))
    (localTest : LocalTests yes no run score cost)
    (r : Fin m → R) (s : S) :
    (p.vec m).E (fun x => ∑ i, trial yes no run score i m x r s) ≤
    (p.vec m).E (fun x => ∑ i, trial yes no run score i 0 x r s) + m*(m*(2*η)) := by
  rw [D.sum, D.sum]
  have h := sum_le_sum (s:=univ) (fun i _ =>
    all_moves yes no run score cost p hp tiny localTest r s i m le_rfl)
  simpa only [sum_add_distrib, sum_const, nsmul_eq_mul,card_univ,Fintype.card_fin] using h

end
end Iso
