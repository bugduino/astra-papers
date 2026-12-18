import Gram
import Pinning
namespace Astra
noncomputable section
open Classical Finset Module Submodule Matrix MvPolynomial
variable {σ α β ι θ : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype ι] [Fintype θ]

lemma fibers_bound [DecidableEq θ] (f : ι → θ) (m : ℕ)
    (h : ∀ a : θ, Fintype.card {i // f i = a} ≤ m) :
    Fintype.card ι ≤ Fintype.card θ * m := by
  have he : (univ : Finset ι).card = ∑ a : θ, (univ.filter fun i => f i = a).card :=
    card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
  rw [← card_univ,he]
  simpa using sum_le_card_nsmul univ (fun a : θ => (univ.filter fun i => f i = a).card) m
    (fun a _ => by simpa [Fintype.card_subtype] using h a)

def gridCost (q p : ℕ) := q * ((p-1) * (q*4)) + 1

/-- Entries of a solution in a detecting set complete the system to an
injective one. Only the entries on that set are new real parameters. -/
theorem chart (M : Matrix α β (Poly σ)) (J : Finset β)
    (hm : ∀ i j, (M i j).totalDegree ≤ 2)
    (grid : Finset ℝ) (y : ι → V β) (x : ι → V σ)
    (hinj : Function.Injective y) (hy : ∀ i j, y i j ∈ grid)
    (hk : ∀ i, Detects J (LinearMap.ker (M.map (eval (x i))).mulVecLin))
    (he : ∀ i, (M.map (eval (x i))) *ᵥ y i = 0) :
    Fintype.card ι ≤ gridCost (Fintype.card β) grid.card ^ (Fintype.card σ + J.card) := by
  let A : Matrix (α ⊕ J) β (Poly (σ ⊕ J)) := Matrix.of fun r j => match r with
    | .inl a => rename Sum.inl (M a j)
    | .inr i => if i.val = j then 1 else 0
  let b : α ⊕ J → Poly (σ ⊕ J) := Sum.elim (fun _ => 0) (fun i => X (Sum.inr i))
  let z : ι → V (σ ⊕ J) := fun i => Sum.elim (x i) (fun j => y i j.val)
  have old (i : ι) (w : V β) (a : α) : ((A.map (eval (z i))) *ᵥ w) (Sum.inl a) =
      ((M.map (eval (x i))) *ᵥ w) a := by
    simp only [A,Matrix.mulVec,dotProduct,map_apply,Matrix.of_apply,eval_rename]
    rfl
  have new (i : ι) (w : V β) (j : J) : ((A.map (eval (z i))) *ᵥ w) (Sum.inr j) =
      w j.val := by simp [A,Matrix.mulVec,dotProduct,ite_mul]
  have hdeg (i j) : (A i j).totalDegree ≤ 2 := by
    cases i with
    | inl a => exact (totalDegree_rename_le _ _).trans (hm a j)
    | inr j' => simp only [A,Matrix.of_apply]; split <;> simp
  have hb (i) : (b i).totalDegree ≤ 2 := by cases i <;> simp [b]
  have hin (i) : LinearMap.ker (A.map (eval (z i))).mulVecLin = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    have hz : (A.map (eval (z i))) *ᵥ w = 0 := hw
    rw [mem_bot]
    apply hk i w
    · show (M.map (eval (x i))) *ᵥ w = 0
      ext a
      rw [← old i w a,hz]
      rfl
    · intro j hj
      rw [← new i w ⟨j,hj⟩,hz]
      rfl
  have eq (i) : (A.map (eval (z i))) *ᵥ y i = (eval (z i)) ∘ b := by
    funext j
    cases j with
    | inl a => simp [old,he,b]
    | inr a => simp [new,z,b]
  simpa [gridCost,Fintype.card_sum] using gram_grid A b hdeg hb grid y z hinj hy hin eq

theorem bad_grid (M : θ → Matrix α β (Poly σ))
    (hm : ∀ a i j, (M a i j).totalDegree ≤ 2)
    (grid : Finset ℝ) (y : ι → V β) (u : ℕ)
    (hinj : Function.Injective y) (hy : ∀ i j, y i j ∈ grid)
    (bad : ∀ i, ∃ a x, finrank ℝ (LinearMap.ker ((M a).map (eval x)).mulVecLin) ≤ u ∧
        ((M a).map (eval x)) *ᵥ y i = 0) :
    Fintype.card ι ≤ (Fintype.card θ * 2^Fintype.card β) *
      gridCost (Fintype.card β) grid.card ^ (Fintype.card σ + u) := by
  choose a x hdim hzero using bad
  choose J hJ det using fun i => detecting (LinearMap.ker ((M (a i)).map (eval (x i))).mulVecLin)
  let f : ι → θ × Finset β := fun i => (a i,J i)
  rw [← Fintype.card_finset,← Fintype.card_prod]
  apply fibers_bound f
  rintro ⟨c,T⟩
  let B := {i // f i = (c,T)}
  by_cases hn : Nonempty B
  · have eq (i : B) : a i.val = c ∧ J i.val = T := Prod.mk.inj i.property
    obtain ⟨i⟩ := hn
    have small : T.card ≤ u := by rw [← (eq i).2]; exact (hJ _).trans (hdim _)
    have hd (j : B) : Detects T (LinearMap.ker ((M c).map (eval (x j.val))).mulVecLin) := by
      have h := det j.val
      rw [(eq j).1,(eq j).2] at h
      exact h
    have he (j : B) : ((M c).map (eval (x j.val))) *ᵥ y j.val = 0 := by
      have h := hzero j.val
      rw [(eq j).1] at h
      exact h
    have hb := chart (M c) T (hm c) grid (fun j : B => y j.val) (fun j => x j.val)
      (hinj.comp Subtype.val_injective) (fun j => hy j.val) hd he
    exact hb.trans (Nat.pow_le_pow_right (by unfold gridCost; omega)
      (Nat.add_le_add_left small _))
  · haveI : IsEmpty B := not_nonempty_iff.mp hn
    change Fintype.card B ≤ _
    rw [Fintype.card_eq_zero]
    exact Nat.zero_le _

#print axioms bad_grid
end
end Astra
