import Agreement.Bilinear
import Agreement.Residual

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {n w : ℕ}

namespace Predictor
variable (P : Predictor F Y n w) (π : Mat F n →ₗ[F] Y)

def leftSpace (G : Finset (Mat F n)) (B : Mat F n) :=
  Submodule.span F (Set.range (fun A : G => A.val-B))

def rightSpace (T : Finset (Mat F n)) :=
  (differences F P.graph T).map (LinearMap.fst F _ _)

theorem assemble (G T : Finset (Mat F n)) (B : Mat F n) (b : ℝ) (hb : 0 ≤ b)
    (bound : ∀ A ∈ G, (finrank F (LinearMap.range ((P.err π A B).domRestrict
      (differences F P.graph T))) : ℝ) ≤ b) :
    Scheme (leftSpace G B) (P.rightSpace T) (fun A X => π (A*X)) (w+(n:ℝ)*n*b) := by
  let v : G → Mat F n := fun A => A.val-B
  obtain ⟨J,a,ai,sp,li⟩ := exists_linearIndependent' F v
  letI : Finite J := Finite.of_injective _ ai
  letI : Fintype J := Fintype.ofFinite _
  obtain ⟨u,hu⟩ := extend_coordinates _ li
  rw [sp] at hu
  have hc : (Fintype.card J : ℝ) ≤ (n:ℝ)*n := by
    have e := (Submodule.span F (Set.range (v ∘ a))).finrank_le
    rw [finrank_span_eq_card li,dimMat] at e
    exact_mod_cast e
  obtain ⟨m,E,hE,hE'⟩ := P.error_forms π (differences F P.graph T) B
  let e (j : J) := E (a j).val
  let f (i : Fin w) (j : J) := P.f i (a j).val - P.f i B
  let l (i : Fin w) : Mat F n →ₗ[F] F := ∑ j, f i j • u j
  let L (A X : Mat F n) := ∑ i, (l i A * m i X) • P.C i
  let R (A X : Mat F n) := ∑ j, u j A • e j X
  have err : Scheme (leftSpace G B) (P.rightSpace T) R ((n:ℝ)*n*b) := by
    refine (residual_scheme _ _ u e b ?_).mono (mul_le_mul_of_nonneg_right hc hb)
    intro j
    exact le_trans (Nat.cast_le.mpr (hE (a j).val)) (bound _ (a j).property)
  have old : Scheme (leftSpace G B) (P.rightSpace T) L w :=
    ⟨Fin w,inferInstance,l,m,P.C,by simp,fun _ _ _ _ => rfl⟩
  obtain ⟨I,fi,l',m',C',cnt,eq⟩ := old.add err
  refine ⟨I,fi,l',m',C',cnt,?_⟩
  intro A hA X hX
  exact (sum_correction (v ∘ a) π P.C f m e u A X (hu A hA)
    (fun j => hE' (a j).val X hX)).trans (eq A hA X hX)

theorem left_diff (G : Finset (Mat F n)) (B : Mat F n) :
    ∀ x ∈ G, ∀ y ∈ G, x-y ∈ leftSpace G B := by
  have h (x : Mat F n) (hx : x ∈ G) : x-B ∈ leftSpace G B :=
    Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩
  intro x hx y hy
  simpa only [sub_sub_sub_cancel_right] using (leftSpace G B).sub_mem (h x hx) (h y hy)

theorem right_diff (T : Finset (Mat F n)) :
    ∀ x ∈ T, ∀ y ∈ T, x-y ∈ P.rightSpace T := by
  intro x hx y hy
  exact ⟨P.graph x - P.graph y, Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,rfl⟩

end Predictor
end
end Agreement
