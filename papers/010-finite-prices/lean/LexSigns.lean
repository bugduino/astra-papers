import WalkWork
namespace Astra.Finite.Lex
noncomputable section
open Classical Finset Submodule
variable {I : Type} [Fintype I] {d : ℕ} {a b : V I} {q r : List (V I)}

/-- Read the first nonzero score. A list of directions may tie. -/
def plus : List (V I) → V I → Prop
 | [],_ => False
 | x::xs,u => 0 < form u x ∨ (form u x = 0 ∧ plus xs u)

lemma fs (x : V I) : form (a-b) x = form a x - form b x := by
  simp [form,sub_mul,sum_sub_distrib]

lemma tie (h : ¬plus q a) (k : ¬plus q (-a)) : ∀ x ∈ q, form a x = 0 := by
  induction q with
  | nil => simp
  | cons x q ih =>
    have e : form (-a) x = -form a x := by simp [form]
    simp only [plus,e] at h k
    have hh : form a x = 0 := by
      have := not_or.mp h |>.1
      have := not_or.mp k |>.1
      linarith
    rw [hh] at h k
    simp at h k
    simp [hh]; exact ih h k

lemma sep (S : Finset (V I)) (q : List (V I)) :
    ∃ p : V I, ∀ w ∈ S, plus q w ↔ 0 < form w p := by
  induction q with
  | nil => exact ⟨0,fun w _ => by simp [plus,form]⟩
  | cons x q ih =>
    obtain ⟨p,hp⟩ := ih
    let B (w : V I) := |form w p| / |form w x|
    let c := (∑ w ∈ S, B w) + 1
    refine ⟨c • x + p,fun w hw => ?_⟩
    have hc : B w < c := lt_add_of_le_of_pos
      (single_le_sum (f:=B) (fun u _ => by unfold B; positivity) hw) zero_lt_one
    rw [plus,form_add,form_smul,hp w hw]
    rcases lt_trichotomy 0 (form w x) with h|h|h
    · have h' := (div_lt_iff₀ (abs_pos.mpr h.ne')).mp hc
      rw [abs_of_pos h] at h'
      exact iff_of_true (.inl h) (by linarith [neg_le_abs (form w p)])
    · simp [←h]
    · have h' := (div_lt_iff₀ (abs_pos.mpr h.ne)).mp hc
      rw [abs_of_neg h] at h'
      exact iff_of_false (by rintro (v|⟨v,_⟩) <;> linarith)
        (by linarith [le_abs_self (form w p)])

lemma keep (h : ∀ x ∈ q, 0 ≤ form a x) (t : plus r a) : plus (q++r) a := by
  induction q with
  | nil => exact t
  | cons x xs ih =>
    rcases (h x (by simp)).eq_or_lt with hz|hz
    · exact .inr ⟨hz.symm,ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))⟩
    · exact .inl hz

lemma coherent (h : ∀ x ∈ q, form a x = form b x) (d e : List (V I)) :
    (plus (q++d) a ↔ plus (q++e) b) ∨ ∀ x ∈ q, form a x = 0 := by
  induction q with
  | nil => simp
  | cons x xs ih =>
    have z := h x (by simp)
    by_cases u : form a x = 0
    · rcases ih (fun v hv => h v (by simp [hv])) with k|k
      · left; simp [plus,←z,u,k]
      · right; simp [u]; exact k
    · left; simp [plus,←z,u]
#print axioms sep
end
end Astra.Finite.Lex
