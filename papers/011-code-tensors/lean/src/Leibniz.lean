import Models

/-! Exact product rule for the coefficient measured on distinct rows.
The two inputs can have any degrees. -/
noncomputable section
namespace Candidate
open Finset MvPolynomial
open scoped Classical
variable {R Q : Type} [DecidableEq R] [DecidableEq Q]

def mark (S : Finset R) (a : R → Q) : R × Q →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single (i,a i) 1

theorem mark_apply (S : Finset R) (a : R → Q) (i : R) (b : Q) :
    mark S a (i,b) = if i ∈ S ∧ a i = b then 1 else 0 := by
  rw [mark, Finsupp.finset_sum_apply]
  by_cases hi : i ∈ S
  · rw [sum_eq_single_of_mem i hi]
    · simp [Finsupp.single_apply,hi]
    · intro k _ h
      simp [Finsupp.single_apply,h]
  · rw [sum_eq_zero]
    · simp [hi]
    · intro k hk
      have h : k ≠ i := fun e => hi (e ▸ hk)
      simp [Finsupp.single_apply,h]

omit [DecidableEq Q] [DecidableEq R] in
theorem mark_local (S : Finset R) (a : R → Q) :
    mark S a = ∑ i : S, Finsupp.single (i.val,readRows S a i) 1 := by
  rw [mark,← sum_attach]
  rfl

variable [Fintype R]

theorem mark_full (a : R → Q) (i : R) (b : Q) :
    label a (i,b) = if a i = b then 1 else 0 := by
  simpa only [mem_univ,true_and] using mark_apply univ a i b

omit [Fintype R] in
theorem mark_inj (a : R → Q) : Function.Injective (fun S : Finset R => mark S a) := by
  intro S T h
  ext i
  have E := DFunLike.congr_fun h (i,a i)
  simp only [mark_apply, and_true] at E
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all

theorem measured_mul (p q : Poly (R × Q)) (a : R → Q) :
    measured (p*q) a = ∑ S : Finset R, coeff (mark S a) p * coeff (mark Sᶜ a) q := by
  rw [measured,coeff_mul]
  symm
  apply sum_bij (fun S _ => (mark S a, mark Sᶜ a))
  · intro S _
    rw [mem_antidiagonal]
    ext ⟨i,b⟩
    simp only [Finsupp.add_apply,mark_apply,mark_full,mem_compl]
    split_ifs <;> simp_all
  · intro S _ T _ h
    exact mark_inj a (congrArg Prod.fst h)
  · rintro ⟨l,r⟩ hl
    have e : l + r = label a := mem_antidiagonal.mp hl
    let S := univ.filter (fun i => l (i,a i) = 1)
    refine ⟨S,mem_univ _,Prod.ext ?_ ?_⟩ <;>
      ext ⟨i,b⟩ <;>
      have t := DFunLike.congr_fun e (i,b) <;>
      simp only [Finsupp.add_apply,mark_full] at t <;>
      simp only [mark_apply,S,mem_compl,mem_filter,mem_univ,true_and] <;>
      by_cases eq : a i = b
    all_goals
      first
      | subst b; simp only [if_true,and_true] at *; split <;> omega
      | simp only [eq, and_false,if_false] at *; omega
  · intros; rfl

omit [DecidableEq Q] in
def properPart (p q : Poly (R × Q)) (a : R → Q) :=
  ∑ S ∈ univ.filter Proper, coeff (mark S a) p * coeff (mark Sᶜ a) q

omit [DecidableEq Q] in
theorem proper_cost (p q : Poly (R × Q)) (K : ℕ) (hk : 2^Fintype.card R ≤ K) :
    Partitions K (properPart p q) := by
  let ι := {S : Finset R // Proper S}
  let piece := fun (S : ι) (a : R → Q) =>
    coeff (mark S.val a) p * coeff (mark S.valᶜ a) q
  refine ⟨ι, inferInstance, piece, ?_, ?_, ?_⟩
  · exact (Fintype.card_subtype_le _).trans (Fintype.card_finset.le.trans hk)
  · rintro ⟨S,hS⟩
    refine ⟨S,hS,fun a => coeff (∑ i : S, Finsupp.single (i.val,a i) 1) p,
        fun b => coeff (∑ i : ↥Sᶜ, Finsupp.single (i.val,b i) 1) q,?_⟩
    intro a
    simp only [piece,mark_local]
  · intro a
    exact sum_subtype _ (fun S => by simp) _

theorem increment_mul (p q : Poly (R × Q)) (hp : constantCoeff p = 0) :
    measured (p*q) = constantCoeff q • measured p + properPart p q := by
  funext a
  rw [measured_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,properPart,sum_filter]
  rw [constantCoeff_eq] at hp ⊢
  let x := fun S : Finset R => coeff (mark S a) p * coeff (mark Sᶜ a) q
  have eq (S : Finset R) : x S =
      (if S = univ then coeff 0 q * measured p a else 0) + if Proper S then x S else 0 := by
    by_cases h : S = univ
    · subst S
      simp [x,Proper,mark,measured,label,mul_comm]
    by_cases hs : S.Nonempty
    · simp [Proper,h,hs]
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [x,mark,hp,Proper,show (∅ : Finset R) ≠ univ by simpa [not_nonempty_iff_eq_empty.mp hs] using h]
  have F := sum_congr (s₁ := univ) rfl (fun S _ => eq S)
  rw [sum_add_distrib] at F
  simpa only [sum_ite_eq',mem_univ,if_true] using F
end Candidate
