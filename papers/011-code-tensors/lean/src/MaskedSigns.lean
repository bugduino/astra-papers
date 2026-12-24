import JointSurvival
noncomputable section
namespace Candidate
open Finset
open scoped Classical ComplexConjugate
variable {V A Q : Type} [Fintype V] [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q] {n : ℕ}

omit [DecidableEq A] in
theorem mass_orth (f : V → A → ℂ) (h : ∀ i j, i ≠ j → cross (f i) (f j) = 0) :
    mass (fun a => ∑ i, f i a) = ∑ i, mass (f i) := by
  apply Complex.ofReal_injective
  rw [← cross_self,Complex.ofReal_sum]
  simp_rw [← cross_self]
  simp only [cross,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single_of_mem i (mem_univ _)]

  · intro j _ hj
    exact h j i hj

namespace Mask
variable (p : Law)

def columnAt (a : A) (b : labels Q n) (z : ℂ) (m : sample Q n → Prop)
    (u : sample Q n × A) :=
  if u.2 = a ∧ m u.1 then (Real.sqrt (sampleProb p u.1) : ℂ) * (kernel p u.1 b * z)
  else 0

def ByMask (m : sample Q n → Prop) :=
  ∀ i a ω, m (flipAt i a ω) ↔ m ω

omit [Fintype A] in
theorem flip_column (i : Fin n) (a : Q) (c : A) (x : labels Q n) (z : ℂ)
    {m : sample Q n → Prop} (hm : ByMask m) (ω : sample Q n) (u : A) :
    columnAt p c x z m (flipAt i a ω,u) =
      if x i = a then -columnAt p c x z m (ω,u) else columnAt p c x z m (ω,u) := by
  simp only [columnAt,hm i a ω,flip_prob,flip_kernel]
  split_ifs <;> simp_all

theorem column_orth (a b : A) (x y : labels Q n) (z w : ℂ)
    {m l : sample Q n → Prop} (hm : ByMask m) (hl : ByMask l) (ne : a=b → x ≠ y) :
    cross (columnAt p a x z m) (columnAt p b y w l) = 0 := by
  by_cases e : a=b
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (ne e)
    let f (u : sample Q n × A) :=
      conj (columnAt p a x z m u) * columnAt p b y w l u
    let g := (flipAt i (x i)).prodCongr (Equiv.refl A)
    have E (u : sample Q n × A) : f (g u) = -f u := by
      rcases u with ⟨ω,v⟩
      simp only [g,f,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,flip_column p _ _ _ _ _ hm,
        flip_column p _ _ _ _ _ hl,if_true,if_neg (Ne.symm hi),map_neg,neg_mul]
    have H := Equiv.sum_comp g f
    simp_rw [E,sum_neg_distrib] at H
    change ∑ u, f u = 0
    exact (mul_eq_zero.mp (show (2:ℂ) * ∑ u, f u = 0 by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact H)).resolve_left two_ne_zero
  · apply sum_eq_zero
    intro u _
    unfold columnAt
    split_ifs with h k <;> simp_all

theorem column_mass (a : A) (x : labels Q n) (z : ℂ) (m : sample Q n → Prop) :
    mass (columnAt p a x z m) =
      (∑ ω, sampleProb p ω * ‖kernel p ω x‖^2 * (if m ω then 1 else 0)) * ‖z‖^2 := by
  rw [mass,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro ω _
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · by_cases h : m ω
    · simp [columnAt,h,norm_mul,mul_pow,Real.sq_sqrt (sampleProb_nn p ω),mul_assoc]
    · simp [columnAt,h]
  · intro b _ hb
    simp [columnAt,hb]
end Mask
end Candidate
