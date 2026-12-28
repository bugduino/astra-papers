import ListSample
import DirectGraphs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The clique-to-index reduction. The bound at the end of this file
takes the triangle lifting inequality as an explicit premise. -/
noncomputable section
namespace Comparison
open Finset Direct Lists

variable {V B : Type} [DecidableEq V] [Fintype V] [Fintype B]
  {c k m s : ℕ}

theorem clique_dag (hc : 2 ≤ c) (hk : c < k) (hm : 1 ≤ m)
    (hn : k*m ≤ Fintype.card V) (C : Circuit (V × V) s)
    (sep : ∀ (K : Finset V) (χ : V → Fin c), K.card = k →
      C.eval (color χ) < C.eval (clique K)) (L : Fin k → B → Fin c) :
    Nonempty (DAG (Fin k → Fin m) (Fin k × Fin m → B) (Fin k × Fin k)
        (Circuit.Positions s) (liftIndex (collision L))) := by
  classical
  haveI : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  haveI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa [Fintype.card_prod] using hn : Fintype.card (Fin k × Fin m) ≤ Fintype.card V)
  let K (x : Fin k → Fin m) := univ.image fun i => e (i,x i)
  have size (x) : (K x).card = k := by
    have hi : Function.Injective (fun i => e (i,x i)) :=
      fun _ _ he => congrArg Prod.fst (e.injective he)
    unfold K
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  let χ (y : Fin k × Fin m → B) : V → Fin c :=
    Function.extend e (fun p => L p.1 (y p)) (fun _ => ⟨0,by omega⟩)
  let f := Function.invFun e
  have hfe := Function.leftInverse_invFun e.injective
  apply C.comparison_dag (fun x => clique (K x)) (fun y => color (χ y)) _
    (fun x y => sep (K x) (χ y) (size x))
  intro a
  refine ⟨((f a.1).1,(f a.2).1),fun x y hp hq => ?_⟩
  obtain ⟨hne,hi,hj⟩ := (clique_iff _ _).mp hp
  obtain ⟨i,_,hi⟩ := mem_image.mp hi
  obtain ⟨j,_,hj⟩ := mem_image.mp hj
  have he : χ y a.1 = χ y a.2 := by
    by_contra hn
    have ht := (color_iff (χ y) a).mpr hn
    simp [ht] at hq
  rw [← hi,← hj] at he hne ⊢
  change e (i,x i) ≠ e (j,x j) at hne
  change collision L (fun i => y (i,x i)) (((Function.invFun e) _).1,((Function.invFun e) _).1)
  simp only [hfe _,collision,takeHole]
  refine ⟨fun h => hne (by rw [h]),?_⟩
  simpa only [χ,e.injective.extend_apply] using he

/-- A finite parameter instance of the lifting inequality. -/
def IndexAt (k m b : ℕ) (u : ℝ) :=
  ∀ (B A J : Type) [Fintype B] [Nonempty B] [Fintype J], Fintype.card B = b →
  ∀ {R : (Fin k → B) → A → Prop} (ht : ∀ z, ∃ a, R z a),
    DAG (Fin k → Fin m) (Fin k × Fin m → B) A J (liftIndex R) →
    (m:ℝ)^(u*width ht) ≤ Fintype.card J

theorem clique_from_index {d : ℕ} (hd : 4 ≤ d) (hc : 2 ≤ c) (hk : c < k)
    (hm : 1 ≤ m) (hn : k*m ≤ Fintype.card V) (C : Circuit (V × V) s)
    (sep : ∀ (K : Finset V) (χ : V → Fin c), K.card = k →
      C.eval (color χ) < C.eval (clique K)) {u : ℝ} (hu : 0 ≤ u)
    (lift : ∀ b, 2 ≤ b → b ≤ d + 2 + draws (2*d) k → IndexAt k m b u) :
    (m:ℝ)^(u * (1-3/d) * (c+1)) ≤ 3*s+1 := by
  obtain ⟨B,hB,hB',L,hmin,hmax,hw⟩ := short_lists hd hc hk
  obtain ⟨D⟩ := clique_dag hc hk hm hn C sep L
  have hs := lift _ hmin hmax B _ _ rfl (total L (by simpa using hk)) D
  rw [Circuit.card_positions] at hs
  push_cast at hs
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) ?_) hs
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hu
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hw' : (d:ℝ) * (c+1) ≤ d * (width (total L (by simpa using hk)) : ℝ) + 3*c := by
    exact_mod_cast hw
  apply le_of_mul_le_mul_left _ hd'
  rw [← mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hd'.ne']
  linarith

end Comparison
