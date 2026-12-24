import Independent
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q] (p : Law)

def twice (a c i : Q) : ℕ := hit a i + hit c i

omit [Fintype Q] in
theorem twice_le (a c i : Q) : twice a c i ≤ 2 := by
  unfold twice hit
  split_ifs <;> decide

omit [Fintype Q] in
theorem pairing (a b c d : Q) (h : ∀ i, twice a c i = twice b d i) :
    (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
  have E := h a
  by_cases hab : a = b
  · subst b
    left
    refine ⟨rfl,?_⟩
    have H := Nat.add_left_cancel (show hit a c + hit c c = hit a c + hit d c from h c)
    by_contra hn
    simp [hit,hn] at H
  by_cases had : a = d
  · subst d
    right
    refine ⟨rfl,?_⟩
    have H := h c
    rw [twice,twice,add_comm (hit b c)] at H
    have e := Nat.add_left_cancel H
    by_contra hn
    simp [hit,hn] at e
  simp [twice,hit,hab,had] at E

theorem balanced (a c : Q) : (∏ i, moment p (twice a c i) (twice a c i)) =
    if a = c then (p.θ : ℂ)⁻¹ else 1 := by
  rw [prod_eq_single_of_mem a (mem_univ _)]
  · rw [simple_moment _ _ _ (twice_le _ _ _) (twice_le _ _ _)]
    by_cases h : a = c <;> simp [h,twice,hit]
  · intro j _ hj
    rw [simple_moment _ _ _ (twice_le _ _ _) (twice_le _ _ _)]
    by_cases h : j = c
    · subst c; simp [twice,hit,hj]
    · simp [twice,hit,hj,h]

theorem isolate_two (x : Q → ℂ) (a c : Q) :
    ∏ i, x i ^ twice a c i = x a * x c := by
  simp only [twice,pow_add,prod_mul_distrib,isolate]

theorem four (a b c d : Q) :
    mean p (fun ω => conj (draw p (ω a)) * draw p (ω b) *
      conj (draw p (ω c)) * draw p (ω d)) =
      (if a=b ∧ c=d then 1 else 0) + (if a=d ∧ c=b then 1 else 0) +
      (if a=b ∧ a=c ∧ a=d then (p.θ : ℂ)⁻¹ - 2 else 0) := by
  have E := independent p (twice a c) (twice b d)
  simp_rw [isolate_two] at E
  have commute (w x y z : ℂ) : w*x*y*z = w*y*(x*z) := by ring
  simp only [commute (conj (draw p _)) _ (conj (draw p _)), E]
  by_cases h : ∀ i, twice a c i = twice b d i
  · simp_rw [← h]
    rw [balanced]
    rcases pairing a b c d h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals by_cases eq : a = c
    all_goals first | subst c; simp; ring | simp [eq,Ne.symm eq]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have z : moment p (twice a c i) (twice b d i) = 0 := by
      rw [simple_moment _ _ _ (twice_le _ _ _) (twice_le _ _ _),if_neg hi]
    have h1 : ¬(a=b ∧ c=d) := by rintro ⟨rfl,rfl⟩; exact hi rfl
    have h2 : ¬(a=d ∧ c=b) := by rintro ⟨rfl,rfl⟩; exact hi (add_comm _ _)
    have h3 : ¬(a=b ∧ a=c ∧ a=d) := fun H => h1 ⟨H.1,H.2.1.symm.trans H.2.2⟩
    rw [prod_eq_zero (mem_univ i) z,if_neg h1,if_neg h2,if_neg h3]
    ring
end Candidate.Mask
