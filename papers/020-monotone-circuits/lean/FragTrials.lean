import FragConvolve

/-! Independent product trials enlarged to a prescribed union. K U is the
unnormalized expected counting measure of successful component samples
on the event that the union is U. M U is the 2^failures moment on that
same event. The lower bound for every integer z is the averaged inequality
failures ≤ z + 2^(failures-z). -/
noncomputable section
namespace Frag
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {p q : ℝ} {m : ℕ}
    {P : Finset V → Prop} {K : Finset V → Finset V → ℝ} {M : Finset V → ℝ}

structure Trials (P : Finset V → Prop) (p q : ℝ) (m : ℕ)
    (K : Finset V → Finset V → ℝ) (M : Finset V → ℝ) : Prop where
  nn : ∀ U B, 0 ≤ K U B
  sub : ∀ U B, 0 < K U B → B ⊆ U ∧ P B
  cap : ∀ T U, mass (K U) (fun B => T ⊆ B) ≤ m * p^T.card * shifted q T U
  base : ∀ U, ber q U ≤ M U
  moment : (∑ U, M U) ≤ (21/20)^m
  count : ∀ z : ℕ, ∀ U, ((m:ℝ)-z) * ber q U ≤ (∑ B, K U B) + tiny z * M U

def addTrial (P : Finset V → Prop) (q : ℝ) (K : Finset V → Finset V → ℝ) (A C B : Finset V) :=
  K C B + if P A ∧ A = B then ber q C else 0

def factor (P : Finset V → Prop) (A : Finset V) : ℝ := if P A then 1 else 2

lemma factor_mean (p : ℝ) (P : Finset V → Prop) :
    (∑ A, ber p A * factor P A) = 1 + fail p P := by
  conv_rhs => lhs; rw [← ber_sum p V]
  unfold fail
  rw [← sum_add_distrib]
  exact sum_congr rfl fun A _ => by by_cases h : P A <;> simp [factor,h] ; ring

lemma added_total (P : Finset V → Prop) (q : ℝ) (K : Finset V → Finset V → ℝ)
    (A C : Finset V) : (∑ B, addTrial P q K A C B) =
      (∑ B, K C B) + (if P A then ber q C else 0) := by
  by_cases h : P A <;> simp [addTrial,h,sum_add_distrib]

lemma added_cap (h : Trials P p q m K M) (hq : 0 ≤ q) (hq1 : q ≤ 1) (T A C : Finset V) :
    mass (addTrial P q K A C) (fun B => T ⊆ B) ≤
      m * p^T.card * shifted q T C + (if T ⊆ A then ber q C else 0) := by
  have he : mass (addTrial P q K A C) (fun B => T ⊆ B) =
      mass (K C) (fun B => T ⊆ B) + (if P A ∧ T ⊆ A then ber q C else 0) := by
    rw [mass_ind,mass_ind]
    simp only [addTrial, add_mul, sum_add_distrib]
    by_cases ha : P A
    · simp only [ha,true_and,ite_mul,zero_mul,Fintype.sum_ite_eq]
      by_cases ht : T ⊆ A <;> simp [ind,ht]
    · simp [ha]
  rw [he]
  refine add_le_add (h.cap T C) ?_
  by_cases ha : P A <;> by_cases ht : T ⊆ A <;> simp [ha,ht,ber_nn hq hq1]

lemma added_count (h : Trials P p q m K M) (z : ℕ) (A C : Finset V) :
    ((↑(m+1 : ℕ):ℝ)-z) * ber q C ≤
      (∑ B, addTrial P q K A C B) + tiny z * (factor P A * M C) := by
  rw [added_total,Nat.cast_succ]
  by_cases ha : P A
  · simp only [factor,if_pos ha,one_mul]
    linarith only [h.count z C]
  simp only [factor,if_neg ha,add_zero]
  cases z with
  | zero =>
    have hh := h.count 0 C
    norm_num [tiny] at hh ⊢
    linarith only [hh,h.base C]
  | succ z =>
    rw [tiny_add,Nat.cast_succ,show tiny 1 = 1/2 by norm_num [tiny]]
    linarith only [h.count z C]

theorem Trials.next (h : Trials P p q m K M) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hp : 0 < p) (h1 : p ≤ 1) (hfail : fail p P ≤ 1/20) :
    Trials P p (p*(1-q)+q) (m+1) (glue p (addTrial P q K))
      (conv p (fun A C => factor P A * M C)) := by
  have hn (A C B : Finset V) : 0 ≤ addTrial P q K A C B := by
    unfold addTrial
    refine add_nonneg (h.nn _ _) ?_
    split <;> simp [ber_nn hq hq1]
  have hb (C : Finset V) := (ber_nn hq hq1 C).trans (h.base C)
  refine ⟨glue_nn hp h1 hn,?_,?_,?_,?_,?_⟩
  · intro U B hB
    obtain ⟨A,C,ha,rfl⟩ := glue_pos hp h1 hB
    by_cases hk : 0 < K C B
    · exact ⟨(h.sub _ _ hk).1.trans subset_union_right,(h.sub _ _ hk).2⟩
    have hh : P A ∧ A = B := by
      by_contra hn
      simp [addTrial,hn,hk] at ha
    exact ⟨hh.2 ▸ subset_union_left,hh.2 ▸ hh.1⟩
  · intro T U
    rw [conv_sum]
    refine le_trans (conv_mono hp.le h1 (added_cap h hq hq1 T) U) ?_
    rw [conv_add,conv_smul,conv_shift_right hp,conv_shift_left hp,Nat.cast_succ]
    exact le_of_eq (by ring)
  · intro U
    rw [← conv_ber hp]
    refine conv_mono hp.le h1 (fun A C => (h.base C).trans ?_) _
    exact le_mul_of_one_le_left (hb _) (by unfold factor; split <;> norm_num)
  · rw [conv_overall,pow_succ']
    simp only [← mul_sum, ← mul_assoc, ← sum_mul]
    rw [factor_mean]
    exact mul_le_mul (by linarith) h.moment (sum_nonneg fun C _ => hb C) (by norm_num)
  · intro z U
    rw [conv_total, ← conv_ber hp, ← conv_smul, ← conv_smul, ← conv_add]
    exact conv_mono hp.le h1 (added_count h z) U

theorem trials (m : ℕ) (hp : 0 < p) (hfail : fail p P ≤ 1/20)
    (hbudget : (m:ℝ)*p ≤ q) (hq1 : q ≤ 1) : ∃ K M, Trials P p q m K M := by
  induction m generalizing q with
  | zero =>
    have hq : 0 ≤ q := by simpa using hbudget
    refine ⟨fun _ _ => 0,ber q,fun _ _ => le_rfl,fun _ _ h => (lt_irrefl _ h).elim,?_,
      fun _ => le_rfl,by rw [ber_sum,pow_zero],?_⟩
    · simp [mass]
    · intro z U
      rw [Nat.cast_zero,zero_sub,sum_const_zero,zero_add]
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by simp) (ber_nn hq hq1 _))
        (mul_nonneg (tiny_pos _).le (ber_nn hq hq1 _))
  | succ m ih =>
    rw [Nat.cast_succ] at hbudget
    obtain ⟨h1,q',hq,hq1',hm,rfl⟩ := split_rate hp hq1 hbudget
    obtain ⟨K,M,h⟩ := ih hm hq1'
    exact ⟨_,_,h.next hq hq1' hp h1 hfail⟩

end Frag
