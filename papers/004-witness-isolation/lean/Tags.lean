import Moments

/-! A blind distribution on regions. The prefix suppresses small slices.
The unused ambient coordinates keep empty regions rare. -/
namespace Iso
open Finset
noncomputable section

variable {I : Type} [Fintype I]

def pad {t : ℕ} (d : ℕ) (r : Fin t → Row I) (i : Fin d) : Row I :=
  if h : i.val < t then r ⟨i.val,h⟩ else ⟨_,aff_const false⟩

omit [Fintype I] in
theorem pad_eq (s : Finset (V I)) {d t : ℕ} (h : t ≤ d) (r : Fin t → Row I) :
    slice s (pad d r) = slice s r := by
  ext x
  simp only [slice,mem_filter]
  refine and_congr_right fun _ => ⟨fun ha i => ?_,fun ha i => ?_⟩
  · simpa [pad,i.isLt] using ha ⟨i.val,i.isLt.trans_le h⟩
  · unfold pad
    split
    · apply ha
    · rfl

theorem phi_le (s : ℕ) : phi s ≤ 2*s := by
  rcases Nat.eq_zero_or_pos s with h|h
  · simp [h]
  · have hs : (1:ℝ) ≤ s := by exact_mod_cast h
    unfold phi
    apply div_le_self (by positivity)
    linarith

theorem small_start (s : Finset (V I)) (hf : Flat (· ∈ s)) {k : ℕ} (hk : 0 < k) :
    after s (2*k) phi ≤ 1 + 1/(k:ℝ) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  by_cases hs : s.card ≤ k
  · apply le_trans (b:=2 * after s (2*k) (fun i => (i:ℝ)))
    · unfold after
      rw [← D.mul]
      exact D.mono _ fun _ => phi_le _
    · rw [first]
      have h : 2*s.card ≤ 2^(2*k) :=
        le_trans (Nat.mul_le_mul_left 2 hs) Nat.lt_two_pow_self.le
      have hh : 2*(s.card:ℝ) ≤ (2:ℝ)^(2*k) := by exact_mod_cast h
      rw [← mul_div_assoc]
      exact (div_le_one_of_le₀ hh (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · have hl : (k:ℝ) < s.card := by exact_mod_cast (not_le.mp hs)
    have h : after s (2*k) phi ≤ phi s.card := by
      suffices ∀ t, after s t phi ≤ phi s.card from this _
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hn : 0 ≤ after s t (fun i => bit (i=1)) :=
          D.ge _ fun _ => (bit_bounds _).1
        linarith [pay_step s hf t]
    apply h.trans
    have hu : (k:ℝ) ≤ 2*(s.card:ℝ)-1 := by
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hz : 0 < 2*(s.card:ℝ)-1 := hp.trans_le hu
    rw [phi, show (2*(s.card:ℝ))/(2*s.card-1) = 1+1/(2*s.card-1) by field_simp]
    exact add_le_add_left (one_div_le_one_div_of_le hp hu) _

theorem shifted (s : Finset (V I)) (hf : Flat (· ∈ s)) {k : ℕ} (hk : 0 < k)
    (t : ℕ) : ∑ i : Fin t, after s (2*k+i.val) (fun n => bit (n=1)) ≤ 1+1/(k:ℝ) := by
  let f (i : ℕ) := after s (2*k+i) phi
  have h (i : ℕ) : after s (2*k+i) (fun n => bit (n=1)) = f i - f (i+1) :=
    eq_sub_of_add_eq (pay_step s hf (2*k+i))
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), sum_range_sub']
  exact (sub_le_self _ (D.ge _ fun _ => phi_nn _)).trans (small_start s hf hk)

def tags (I : Type) [Fintype I] (k t : ℕ) [NeZero t] : D (Fin (2*k+t) → Row I) :=
  (D.avg (Fin t)).bind fun j =>
    ((rowLaw I).vec (2*k+j.val)).map (pad (2*k+t))

theorem tags_eq (s : Finset (V I)) (k t : ℕ) [NeZero t] (g : ℕ → ℝ) :
    (tags I k t).E (fun r => g (slice s r).card) =
      (D.avg (Fin t)).E (fun j => after s (2*k+j.val) g) := by
  simp only [tags,D.eval_bind,D.eval_map,after]
  exact D.congr _ fun j => D.congr _ fun r =>
    congrArg (fun z : Finset (V I) => g z.card) (pad_eq s (by omega) r)

theorem tag_upper (s : Finset (V I)) (hf : Flat (· ∈ s)) {k : ℕ} (hk : 0 < k)
    (t : ℕ) [NeZero t] :
    (tags I k t).E (fun r => bit ((slice s r).card = 1)) ≤ (1+1/(k:ℝ))/t := by
  rw [tags_eq s k t (fun n => bit (n=1)),D.avg_eq,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (shifted s hf hk t) (by positivity)

theorem tag_lower [DecidableEq I] {k : ℕ} (hk : 0 < k) (t : ℕ) [NeZero t]
    (hd : 3*k+t ≤ Fintype.card I) :
    1-1/(k:ℝ) ≤ (tags I k t).E (fun r => bit ((slice univ r).Nonempty)) := by
  have he (s : Finset (V I)) : bit s.Nonempty = 1 - bit (s.card=0) := by
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    · simp [h,(card_pos.mpr h).ne']
  simp_rw [he, D.sub, D.const, tags_eq univ k t (fun n => bit (n=0))]
  apply sub_le_sub_left
  apply D.le
  intro i
  apply empty_bound _ _ (by positivity)
  have hc : (univ : Finset (V I)).card = 2^Fintype.card I := by
    classical
    simp [V,Fintype.card_fun]
  rw [hc,le_div_iff₀ (by positivity)]
  have heq : k*2^(2*k+i.val) ≤ 2^Fintype.card I := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=k)).le)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast heq
end
end Iso
