import Trace
namespace Astra
noncomputable section
open Classical Finset Module MvPolynomial
variable {L E : Type} [Fintype L] [AddCommGroup E] [Module ℝ E]
    {R d : ℕ}

lemma count_quotient (W : L → Submodule ℝ E) (H : Submodule ℝ E) (d : ℕ)
    (T : Submodule ℝ E) (ht : H ≤ T) :
    BlockIntersection.bad W H d T =
      ∑ e : Fin d → L, if (∃ x ∈ T, x ∉ H ∧ ∀ j, x ∈ W (e j) ⊔ H) then 1 else 0 := by
  induction d generalizing T with
  | zero =>
    have he : H < T ↔ ∃ x ∈ T, x ∉ H := by
      constructor
      · intro hh
        by_contra! h
        exact (not_le_of_gt hh) (fun _ hx => h _ hx)
      · rintro ⟨x,hx,hx2⟩
        exact lt_of_le_of_ne ht (fun h => hx2 (h.symm ▸ hx))
    simp [BlockIntersection.bad,he]
  | succ d ih =>
    rw [BlockIntersection.bad,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => L)),
      Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [ih _ (le_inf le_sup_right ht)]
    apply sum_congr rfl
    intro e _
    simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,Submodule.mem_inf]
    apply if_congr _ rfl rfl
    exact ⟨fun ⟨x,⟨a,b⟩,c,f⟩ => ⟨x,b,c,a,f⟩,fun ⟨x,b,c,a,f⟩ => ⟨x,⟨a,b⟩,c,f⟩⟩

lemma count_marked (W : L → Submodule ℝ E) (H : Submodule ℝ E) (d : ℕ) :
    BlockIntersection.bad W H d ⊤ =
      ((univ.filter (Marked W H (d:=d))).card : ℤ) := by
  rw [count_quotient _ _ _ _ le_top]
  simp [Marked,← sum_boole]

variable {σ X J : Type} [Fintype σ] [Fintype X] [Fintype J]

def polyClass (P : X → Poly σ) : Finset (Finset X) :=
  univ.filter fun A => ∃ z, ∀ e, e ∈ A ↔ eval z (P e) = 0

def traceSet (A : Finset X) (x : J → X) : Finset J :=
  univ.filter fun j => x j ∉ A

theorem poly_trace (P : X → Poly σ) (x : J → X) {D : ℕ} (h : ∀ i, (P i).totalDegree ≤ D) :
    ((polyClass P).image (fun A => traceSet A x)).card ≤
      (Fintype.card J * D + 1)^Fintype.card σ := by
  let T := (polyClass P).image (fun A => traceSet A x)
  have he (t : T) : ∃ z, ∀ j, j ∈ t.val ↔ eval z (P (x j)) ≠ 0 := by
    obtain ⟨A,hA,hx⟩ := mem_image.mp t.property
    obtain ⟨z,hz⟩ := (mem_filter.mp hA).2
    exact ⟨z,by simp [← hx,traceSet,hz]⟩
  choose z hz using he
  simpa only [Fintype.card_coe] using zero_patterns (P ∘ x) z Subtype.val
    Subtype.val_injective hz (fun i => h _)

#print axioms count_marked
#print axioms poly_trace
end
end Astra
