import Agreement.Receivers
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.FieldTheory.Finite.Basic

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical Polynomial
variable {F I : Type} [Field F] [Fintype F] [Fintype I] [Nonempty I] {n w : ℕ}

theorem exact_predictor (F : Type) [Field F] (n : ℕ) :
    ∃ P : Predictor F (Mat F n) n (ordinaryRank F n), ∀ A X, P.eval A X = A*X := by
  obtain ⟨l,m,z,h⟩ := exact_at_rank F n
  exact ⟨⟨0,0,fun i A => l i A,fun i X => m i X,z⟩,fun A X => by
    simpa [Predictor.eval] using (h A X).symm⟩

omit [Fintype F] in
theorem affine_exact (P : Predictor F (Mat F n) n w) (h : ∀ A X, P.eval A X = A*X) :
    ∀ A X, A*X = ∑ i, ((P.f i A-P.f i 0)*(P.g i X-P.g i 0)) • P.C i := by
  intro A X
  have he : A*X = P.eval A X - P.eval 0 X - P.eval A 0 + P.eval 0 0 := by simp [h]
  rw [he]
  simp only [Predictor.eval,mul_sub,sub_mul,sub_smul,sum_sub_distrib]
  abel

def imageLaw (e : I ↪ Mat F n) : Law (Mat F n) where
  wt x := if x ∈ Set.range e then (Fintype.card I:ℝ)⁻¹ else 0
  pos _ := by split_ifs <;> positivity
  total := by
    have hc : (univ.filter fun x => x ∈ Set.range e).card = Fintype.card I := by
      have hh : (univ.filter fun x => x ∈ Set.range e) = univ.image e := by
        ext x
        simp [Set.mem_range]
      rw [hh,card_image_of_injective _ e.injective,card_univ]
    rw [← sum_filter,sum_const,nsmul_eq_mul,hc,mul_inv_cancel₀ (by positivity)]

theorem image_entropy (e : I ↪ Mat F n) :
    entropy (imageLaw e) = Real.logb (Q F) (Fintype.card I) / (n:ℝ)^2 := by
  have he : maxAtom (imageLaw e) = (Fintype.card I:ℝ)⁻¹ := by
    apply le_antisymm
    · apply sup'_le
      intro i _
      simp only [imageLaw]
      split_ifs
      · exact le_rfl
      · positivity
    · obtain ⟨x⟩ := (inferInstance : Nonempty I)
      have h := le_sup' (imageLaw e).wt (mem_univ (e x))
      simpa only [imageLaw,if_pos (Set.mem_range_self x)] using h
  rw [entropy,he,Real.logb_inv,neg_neg]

omit [Fintype I] [Nonempty I] in
/-- Evaluation at more distinct points than the degree loses no message. -/
theorem evaluation_injective {K : Type} [Field K] {M : ℕ} (u : Fin M → K)
    (hu : Function.Injective u) (f : I → K[X]) (hf : Function.Injective f)
    (deg : ∀ i, (f i).degree < (M : WithBot ℕ)) :
    Function.Injective (fun i j => (f i).eval (u j)) := by
  intro a b eq
  have h (i : I) : (f i).degree < ↑(univ : Finset (Fin M)).card := by simpa using deg i
  apply hf
  rw [Lagrange.eq_interpolate hu.injOn (h a),Lagrange.eq_interpolate hu.injOn (h b)]
  exact congrArg (Lagrange.interpolate univ u) eq

theorem eighth_entropy {d : ℕ}
    (e : (Fin d → ZMod 2) ↪ Mat (ZMod 2) n)
    (hd : d*8=n*n) (hn : 0 < n) :
    entropy (imageLaw e) = 1/8 := by
  rw [image_entropy,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have hq := field_gt (ZMod 2)
  change Real.logb (Q (ZMod 2)) ((Q (ZMod 2))^d) / _ = _
  rw [← Real.rpow_natCast, Real.logb_rpow (by linarith : 0 < Q (ZMod 2)) hq.ne']
  have e' : (d:ℝ)*8 = (n:ℝ)*n := by exact_mod_cast hd
  field_simp
  linarith

theorem low_bit_product (A X : Mat ℕ n) :
    (A*X).map (fun a : ℕ => (a : ZMod 2)) =
      A.map (fun a : ℕ => (a : ZMod 2)) * X.map (fun a : ℕ => (a : ZMod 2)) := by
  ext i j
  simp [Matrix.mul_apply,Matrix.map_apply,Nat.cast_sum,Nat.cast_mul]
omit [Fintype F] in
theorem exact_recovery (P : Predictor F (Mat F n) n w) (h : ∀ A X, P.eval A X = A*X) :
    exactCost F n w := by
  let b := finBasis F (Mat F n)
  let l (i : Fin w) := b.constr F (fun j => P.f i (b j) - P.f i 0)
  let m (i : Fin w) := b.constr F (fun j => P.g i (b j) - P.g i 0)
  have he (j k) : b j * b k = ∑ i, (l i (b j) * m i (b k)) • P.C i := by
    simpa only [l,m,Basis.constr_basis] using affine_exact P h (b j) (b k)
  have e (j) (y : Mat F n) : b j * y = ∑ i, (l i (b j)*m i y) • P.C i := by
    have d : LinearMap.mulLeft F (b j) = ∑ i, (m i).smulRight (l i (b j) • P.C i) := by
      apply b.ext
      intro k
      simp only [LinearMap.mulLeft_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,smul_smul]
      simpa only [mul_comm (l _ (b j))] using he j k
    simpa only [LinearMap.mulLeft_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
      smul_smul,mul_comm (m _ y)] using DFunLike.congr_fun d y
  refine ⟨l,m,P.C,?_⟩
  intro x y
  have d : LinearMap.mulRight F y = ∑ i, (l i).smulRight (m i y • P.C i) := by
    apply b.ext
    intro j
    simpa only [LinearMap.mulRight_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,smul_smul]
      using e j y
  simpa only [LinearMap.mulRight_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,smul_smul]
    using DFunLike.congr_fun d x

end
end Agreement
