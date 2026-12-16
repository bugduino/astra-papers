import Question
namespace Iso
open Finset
noncomputable section
variable {X I : Type} [DecidableEq I]

def masked (s : Finset I) (x : V I) : V I := fun i =>
  if i ∈ s then x i else false

theorem affine_insert (f : Row I) (s : Finset I) (i : I) (hi : i ∉ s) (x : V I) :
    f.val (masked (insert i s) x) =
      (f.val (masked s x) ^^ (x i && coeff f (some i))) := by
  cases h : x i
  · have he : masked (insert i s) x = masked s x := by
      funext j
      by_cases hj : j = i
      · simp [masked,hj,h,hi]
      · simp [masked,hj]
    rw [he]; simp
  · have he : masked (insert i s) x = tri (masked s x) (basis i) (origin I) := by
      funext j
      by_cases hj : j = i
      · simp [tri,basis,origin,masked,hj,hi,h]
      · simp [tri,basis,origin,masked,hj,Ne.symm hj]
    rw [he,f.property]
    simp [coeff,Bool.xor_assoc]

variable [Fintype I]

theorem row_ext {f g : Row I} (h : ∀ i, coeff f i = coeff g i) : f = g := by
  apply Subtype.ext; funext x
  have he (s : Finset I) : f.val (masked s x) = g.val (masked s x) := by
    induction s using Finset.induction_on with
    | empty =>
      have hz : masked ∅ x = origin I := by funext i; simp [masked,origin]
      rw [hz]; exact h none
    | @insert i s hi ih => rw [affine_insert f s i hi,affine_insert g s i hi,ih,h]
  have hu : masked univ x = x := by funext i; simp [masked]
  simpa only [hu] using he univ

theorem basis_ext {f g : Row I} (h0 : f.val (origin I) = g.val (origin I))
    (h : ∀ i, f.val (basis i) = g.val (basis i)) : f = g := by
  apply row_ext
  rintro (_|i)
  · exact h0
  · simp [coeff,h0,h]

theorem constant_on_basis (f : Row I) (h : ∀ i, f.val (basis i) = f.val (origin I))
    (x : V I) : f.val x = f.val (origin I) := by
  have he : f = (⟨_,aff_const (f.val (origin I))⟩ : Row I) := basis_ext rfl h
  exact congrArg (fun r : Row I => r.val x) he

variable {A : Bank X} {n m : ℕ}

theorem dot (r : X → Row I) (v : X → V I)
    (hr : ∀ i, Sig A n (fun x => coeff (r x) i))
    (hv : ∀ i, Sig A m (fun x => v x i)) :
    Sig A (n+ Fintype.card I * (m+n+2)) (fun x => (r x).val (v x)) := by
  have h (s : Finset I) :
      Sig A (n+s.card*(m+n+2)) (fun x => (r x).val (masked s (v x))) := by
    induction s using Finset.induction_on with
    | empty =>
      have he (x : X) : masked ∅ (v x) = origin I := by funext i; simp [masked,origin]
      simp only [he,card_empty,zero_mul,add_zero]
      exact hr none
    | @insert i s hi ih =>
      simp_rw [fun x => affine_insert (r x) s i hi (v x)]
      rw [card_insert_of_not_mem hi,add_mul,one_mul]
      exact (ih.two ((hv i).two (hr (some i)) and) xor).allow (by omega)
  have he (x : X) : masked univ (v x) = v x := by funext i; simp [masked]
  simpa only [he,card_univ] using h univ

theorem dot_fixed (r : Row I) (v : X → V I)
    (hv : ∀ i, Sig A m (fun x => v x i)) :
    Sig A (Fintype.card I * (m+2)) (fun x => r.val (v x)) := by
  simpa only [zero_add,add_zero] using
    dot (fun _ => r) v (fun i => fixed A (coeff r i)) hv

theorem all_signals {J : Type} [Fintype J] (f : J → X → Bool)
    (hf : ∀ i, Sig A n (f i)) :
    Sig A (Fintype.card J * (n+1)) (fun x => decide (∀ i, f i x = true)) := by
  classical
  have h (s : Finset J) :
      Sig A (s.card * (n+1)) (fun x => decide (∀ i ∈ s, f i x = true)) := by
    induction s using Finset.induction_on with
    | empty => simpa using fixed A true
    | @insert i s hi ih =>
      have he : (fun x => decide (∀ j ∈ insert i s, f j x = true)) =
          fun x => f i x && decide (∀ j ∈ s, f j x = true) := by
        funext x
        simp [Finset.forall_mem_insert]
      rw [he,card_insert_of_not_mem hi,add_mul,one_mul]
      exact ((hf i).two ih and).allow (by omega)
  simpa using h univ

end
end Iso
