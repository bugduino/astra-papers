import SplitChoice
noncomputable section
namespace Candidate
open Finset Mask
open scoped Classical ComplexConjugate
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [Nonempty A] {I : Finset R} {n r : ℕ}

namespace Layout
variable (F : Layout I n r)

theorem split_list (hl : 2 ≤ Fintype.card ↥F.L) (hn : 0 < n)
    {K : ℕ} {x : ArrayOn ↥Iᶜ A} (h : Partitions K x) :
    ∃ b : ℕ, b ≤ K ∧ ∃ (sets : Fin b → Fin n → Prop) (g : Fin b → labels A n → ℂ),
      (∀ i, ∃ k, sets i k) ∧ (∀ i, localOn (sets i) (g i)) ∧
        ∀ z, (∀ i, Kills z (sets i) (g i)) → Partitions K (contractInput z (F.asInput x)) := by
  obtain ⟨ι,fi,w,card,ok,eq⟩ := h
  let e := Fintype.equivFin ι
  choose s f H using fun i => F.split_choice hl hn (ok i)
  refine ⟨_,card,fun j => s (e.symm j),fun j => f (e.symm j),
    fun j => (H _).1,fun j => (H _).2.1,?_⟩
  intro z kill
  refine ⟨ι,fi,fun i => contractInput z (F.asInput (w i)),card,?_,?_⟩
  · intro i
    exact (H i).2.2 z (by simpa using kill (e i))
  · intro a
    simp only [contractInput,consume_formula,asInput,splitArray,Function.comp_apply,eq,mul_sum]
    rw [sum_comm]

omit [Nonempty A] in
theorem contract_cost (z : Bra A n) {s K : ℕ} {x : ArrayOn ↥Iᶜ A}
    (h : Arithmetic s K x) : contractInput z (F.asInput x) ∈
      closure {y | Arithmetic (3^n*s) K y} := by
  have E : contractInput z (F.asInput x) =
      rowTest (F.splitArray x) (fun i a => conj (z i a)) := by
    funext y
    rw [contractInput,consume_formula,rowTest]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [E]
  exact F.split_cost x _ (subset_closure h)

omit [Nonempty A] in
theorem contract_sum (z : Bra A n) (x y : ArrayOn ↥Iᶜ A) :
    contractInput z (F.asInput (x+y)) =
    contractInput z (F.asInput x) + contractInput z (F.asInput y) := by
  funext a
  simp only [contractInput,consume_formula,asInput,splitArray,Function.comp_apply,
    Pi.add_apply,mul_add,sum_add_distrib]

end Layout
end Candidate
