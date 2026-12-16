import Binary
import Draws

/-! A telescoping bound for independent affine equations. On a flat of
size s a new row leaves either zero, half or all points. The rational
potential below agrees on that support with a quadratic. -/
namespace Iso
open Finset
noncomputable section
variable {I : Type} [Fintype I]

def phi (s : ℕ) : ℝ := 2*(s:ℝ)/(2*(s:ℝ)-1)
@[simp] theorem phi_zero : phi 0 = 0 := by norm_num [phi]
@[simp] theorem phi_one : phi 1 = 2 := by norm_num [phi]
theorem phi_nn (s : ℕ) : 0 ≤ phi s := by
  cases s with
  | zero => simp
  | succ n =>
    unfold phi
    push_cast
    apply div_nonneg (by positivity)
    linarith [(Nat.cast_nonneg (α:=ℝ) n)]

private theorem quad_support {s t : ℕ} (h : 2 ≤ s)
    (ht : t = 0 ∨ t = s ∨ 2*t = s) :
    phi t = (((6*(s:ℝ)-2)*t) - 4*(t:ℝ)^2) * (((2*(s:ℝ)-1)*(s-1))⁻¹) := by
  have hh : (2:ℝ) ≤ s := by exact_mod_cast h
  have h1 : (2*(s:ℝ)-1) ≠ 0 := by linarith
  have h2 : (s:ℝ)-1 ≠ 0 := by linarith
  rcases ht with rfl|rfl|he
  · simp
  · unfold phi
    field_simp
    ring
  · have ht' : (t:ℝ) = s/2 := by
      have hh' : 2*(t:ℝ)=s := by exact_mod_cast he
      linarith
    unfold phi
    rw [ht',mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    field_simp
    ring

theorem phi_step (s : Finset (V I)) (hf : Flat (· ∈ s)) :
    bit (s.card = 1) + (rowLaw I).E (fun a => phi (cut s a).card) = phi s.card := by
  have hsub (a : Row I) : (cut s a).card ≤ s.card := card_filter_le _ _
  rcases le_or_gt 2 s.card with h|h
  · have hh : (2:ℝ) ≤ s.card := by exact_mod_cast h
    have h1 : (2*(s.card:ℝ)-1) ≠ 0 := by linarith
    have h2 : (s.card:ℝ)-1 ≠ 0 := by linarith
    rw [bit_zero (by omega : s.card ≠ 1),zero_add]
    simp_rw [fun a => quad_support h (cut_sizes hf a)]
    rw [D.right, D.sub, D.mul, D.mul, cut_mean, cut_square, phi]
    field_simp
    ring
  · have he (a : Row I) : phi (cut s a).card = 2*((cut s a).card:ℝ) := by
      have := hsub a
      rcases (show (cut s a).card = 0 ∨ (cut s a).card = 1 by omega) with hz|ho
      · simp [hz]
      · simp [ho]
    simp_rw [he, D.mul, cut_mean]
    rcases (show s.card = 0 ∨ s.card = 1 by omega) with hz|ho
    · norm_num [hz]
    · norm_num [ho]

/-- Every sample is a system of exactly t affine equations. -/
def slice (s : Finset (V I)) {t : ℕ} (r : Fin t → Row I) :=
  s.filter (fun x => ∀ j, (r j).val x = false)

omit [Fintype I] in
theorem slice_succ (s : Finset (V I)) {t : ℕ} (a : Row I) (r : Fin t → Row I) :
    slice s (Fin.cons a r : Fin (t+1) → Row I) = slice (cut s a) r := by
  ext x
  simp [slice, cut, Fin.forall_fin_succ, and_assoc]

def after (s : Finset (V I)) (t : ℕ) (g : ℕ → ℝ) :=
  ((rowLaw I).vec t).E (fun r => g (slice s r).card)

@[simp] theorem after_zero (s : Finset (V I)) (g : ℕ → ℝ) : after s 0 g = g s.card := by
  simp [after,D.vec,slice]

theorem after_succ (s : Finset (V I)) (t : ℕ) (g : ℕ → ℝ) :
    after s (t+1) g = (rowLaw I).E (fun a => after (cut s a) t g) := by
  unfold after
  rw [D.succ]
  simp_rw [slice_succ]

theorem pay_step (s : Finset (V I)) (hf : Flat (· ∈ s)) (t : ℕ) :
    after s t (fun k => bit (k = 1)) + after s (t+1) phi = after s t phi := by
  induction t generalizing s with
  | zero =>
    rw [after_zero,after_zero,after_succ]
    simp only [after_zero]
    exact phi_step s hf
  | succ t ih =>
    rw [after_succ,after_succ s (t+1),after_succ s t phi,← D.add]
    exact D.congr _ fun a => ih _ (cut_flat hf a)

theorem budget (s : Finset (V I)) (hf : Flat (· ∈ s)) (t : ℕ) :
    ∑ i ∈ range t, after s i (fun k => bit (k=1)) ≤ phi s.card := by
  have h (i : ℕ) :
      after s i (fun k => bit (k=1)) = after s i phi - after s (i+1) phi :=
    eq_sub_of_add_eq (pay_step s hf i)
  simp_rw [h]
  rw [sum_range_sub',after_zero]
  exact sub_le_self _ (D.ge _ fun _ => phi_nn _)

end
end Iso
