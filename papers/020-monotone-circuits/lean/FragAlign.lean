import FragAgreements
import FragCopies

/-! Sign alignment for arbitrary finite alphabets and the two shattering
reductions of Sections 5 and 6. -/
noncomputable section
namespace Frag
open Comparison Finset
open scoped Classical
variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
  [Nonempty B] {q r C : ℝ} {S : (V → B) → Prop} {T : Finset V}

def Realizes (D : Finset V → Prop) (σ : Finset V → V → B) (w : V → B) :=
  ∃ E, D E ∧ ∀ i ∈ E, w i = σ E i

def align (σ : Finset V → V → B) (v : V) (b : B) :=
  fun E => Function.update (σ E) v b

omit [Fintype V] [Nonempty B] [DecidableEq B] in
lemma align_one (D : Finset V → Prop) (σ : Finset V → V → B) (v : V) (b : B) (w : V → B) :
    (∑ a, ind (Realizes D (align σ v b)) (Function.update w v a)) ≤
      ∑ a, ind (Realizes D σ) (Function.update w v a) := by
  by_cases h : ∃ E, D E ∧ v ∉ E ∧ ∀ i ∈ E, w i = σ E i
  · obtain ⟨E,he,hv,hw⟩ := h
    refine sum_le_sum fun a _ => ?_
    have hr : Realizes D σ (Function.update w v a) := by
      refine ⟨E,he,fun i hi => ?_⟩
      rw [Function.update_of_ne (show i ≠ v by rintro rfl; contradiction),hw i hi]
    unfold ind
    rw [if_pos hr]
    split <;> norm_num
  have hn (a : B) (ha : a ≠ b) : ¬ Realizes D (align σ v b) (Function.update w v a) := by
    rintro ⟨E,he,ha'⟩
    by_cases hv : v ∈ E
    · exact ha (by simpa [align] using ha' v hv)
    apply h
    refine ⟨E,he,hv,fun i hi => ?_⟩
    have hh : i ≠ v := by rintro rfl; contradiction
    simpa [align,hh] using ha' i hi
  rw [sum_eq_single b]
  · by_cases hb : Realizes D (align σ v b) (Function.update w v b)
    · rw [ind,if_pos hb]
      obtain ⟨E,he,hh⟩ := hb
      have hw : Realizes D σ (Function.update w v (σ E v)) := by
        refine ⟨E,he,fun i hi => ?_⟩
        by_cases hv : i = v
        · subst i; simp
        · simpa [align,hv] using hh i hi
      refine le_trans ?_ (single_le_sum (f := fun a => ind (Realizes D σ) (Function.update w v a))
        (fun _ _ => ind_nn _ _) (mem_univ (σ E v)))
      simp [ind,hw]
    · rw [ind,if_neg hb]
      exact sum_nonneg fun _ _ => ind_nn _ _
  · exact fun a _ ha => by simp [ind,hn a ha]
  · simp

omit [Nonempty B] [DecidableEq B] in
lemma sum_updated (f : (V → B) → ℝ) (v : V) :
    (∑ w, ∑ b, f (Function.update w v b)) = (Fintype.card B:ℝ) * ∑ w, f w := by
  let e : (V → B) × B → (V → B) × B :=
    fun a => (Function.update a.1 v a.2, a.1 v)
  have he : Function.Involutive e := by
    rintro ⟨w,b⟩
    simp [e]
  have hh := Equiv.sum_comp (he.toPerm : (V → B) × B ≃ (V → B) × B) (fun a => f a.1)
  simpa [Fintype.sum_prod_type,e,Function.Involutive.toPerm,← mul_sum] using hh

omit [DecidableEq B] in
lemma align_all (D : Finset V → Prop) (σ : Finset V → V → B) (w : V → B) :
    mass (Law.uniform (V → B)).wt (Realizes D (fun _ => w)) ≤
      mass (Law.uniform (V → B)).wt (Realizes D σ) := by
  let τ (U : Finset V) (E : Finset V) (v : V) := if v ∈ U then w v else σ E v
  have he (U : Finset V) :
      (∑ y, ind (Realizes D (τ U)) y) ≤ ∑ y, ind (Realizes D σ) y := by
    induction U using Finset.induction_on with
    | empty => simp [τ]
    | @insert v U hv ih =>
      have hi : τ (insert v U) = align (τ U) v (w v) := by
        funext E i
        by_cases h : i = v
        · subst i; simp [align,τ]
        · simp [align,τ,h]
      refine le_trans ?_ ih
      rw [hi]
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card B:ℝ))
      rw [← sum_updated _ v, ← sum_updated (ind (Realizes D (τ U))) v]
      exact sum_le_sum fun y _ => align_one D _ _ _ _
  have hh : τ univ = fun _ => w := by funext E i; simp [τ]
  rw [mass_ind,mass_ind,← hh]
  simp only [Law.uniform,← mul_sum]
  exact mul_le_mul_of_nonneg_left (he univ) (by positivity)

end Frag
