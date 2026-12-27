import Agreement.OrdinaryRank
import Agreement.Projection

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F V Y : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
  {n w : ℕ}

theorem list_readout {t : ℕ} (L : (Fin t → V) →ₗ[F] Y) (v : Fin t → V) :
    L v = ∑ i, (L.comp (LinearMap.single F (fun _ : Fin t => V) i)) (v i) := by
  simp only [LinearMap.comp_apply,← map_sum]
  apply congrArg L
  ext i
  simp [Finset.sum_apply,LinearMap.single_apply,Pi.single_apply]

/-- Compile a tuple of encoded products with a linear readout.
The encoders need not be linear. -/
theorem compile_list {r : ℝ} (op : V → V → V)
    (rep : Scheme (⊤ : Submodule F V) ⊤ op r)
    (a b : Mat F n → Y) (A B : Fin w → Mat F n → V)
    (L : (Fin w → V) →ₗ[F] Y) :
    ∃ (k : ℕ) (P : Predictor F Y n k), (k:ℝ) ≤ w*r ∧
      ∀ X Z, P.eval X Z = a X + b Z + L (fun i => op (A i X) (B i Z)) := by
  obtain ⟨I,fi,l,m,z,hb,eq⟩ := rep
  let W := Fin w × I
  let e := (Fintype.equivFin W).symm
  let R (i : Fin w) := L.comp (LinearMap.single F (fun _ : Fin w => V) i)
  let f (p : W) (X : Mat F n) := l p.2 (A p.1 X)
  let g (p : W) (Z : Mat F n) := m p.2 (B p.1 Z)
  let C (p : W) := R p.1 (z p.2)
  refine ⟨Fintype.card W,⟨a,b,f ∘ e,g ∘ e,C ∘ e⟩,?_,?_⟩
  · unfold W
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg w)
  · intro X Z
    unfold Predictor.eval
    change a X + b Z + ∑ i, (f (e i) X * g (e i) Z) • C (e i) = _
    rw [e.sum_comp (fun j => (f j X * g j Z) • C j),Fintype.sum_prod_type,list_readout L]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [eq _ trivial _ trivial,map_sum]
    exact sum_congr rfl fun j _ => (map_smul (R i) _ _).symm

theorem scalar_expansion (F V : Type) [Field F] [Ring V] [Algebra F V] [FiniteDimensional F V] :
    Scheme (⊤ : Submodule F V) ⊤ (fun x y => x*y) ((finrank F V:ℝ)^2) := by
  let b := finBasis F V
  let E (i : Fin (finrank F V)) := LinearMap.mulLeft F (b i)
  have he (A X : V) : ∑ i, b.coord i A • E i X = A*X := by
    have := congrArg (fun M => M*X) (b.sum_repr A)
    simpa only [sum_mul,smul_mul_assoc] using this
  have eq : (fun A X => ∑ i, b.coord i A • E i X) = (fun A X : V => A*X) :=
    funext fun A => funext (he A)
  have h := residual_scheme (⊤ : Submodule F V) ⊤ b.coord E (finrank F V)
    (fun i => Nat.cast_le.mpr (E i).finrank_range_le)
  rw [eq,Fintype.card_fin] at h
  simpa only [sq] using h

theorem exact_scheme (F : Type) [Field F] (n : ℕ) :
    Scheme (⊤ : Submodule F (Mat F n)) ⊤ (fun A X => A*X) (ordinaryRank F n) := by
  obtain ⟨l,m,z,h⟩ := exact_at_rank F n
  exact ⟨Fin (ordinaryRank F n),inferInstance,l,m,z,by simp,fun x _ y _ => h x y⟩
end
end Agreement
