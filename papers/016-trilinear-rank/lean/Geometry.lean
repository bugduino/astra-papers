import Averages

/-! A state retains a subspace X of inputs and works modulo an output subspace Z.
    The price floor refers to every further vanishing restriction. Thus lifting
    is just inclusion of feasible triples, even when the new floor is negative. -/
namespace ThreeSlices
noncomputable section
open Finset Module
open scoped Classical
variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
  [FiniteDimensional F V] [FiniteDimensional F W] [FiniteDimensional F U]

def Floor (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W)
    (A B C s : ℝ) : Prop :=
  ∀ (L : Submodule F U) (Y : Submodule F V) (P : Submodule F W),
    Y ≤ X → Z ≤ P → (∀ u ∈ L, Y.map (T u) ≤ P) →
    s ≤ A*finrank F (U ⧸ L) + B*((finrank F X:ℝ)-finrank F Y) +
      C*((finrank F P:ℝ)-finrank F Z)

variable {T : U →ₗ[F] V →ₗ[F] W} {X : Submodule F V} {Z : Submodule F W}
  {A B C s : ℝ}

omit [FiniteDimensional F W] [FiniteDimensional F U] in
theorem Floor.left (f : Floor T X Z A B C s) (a : U) :
    Floor T (X ⊓ Z.comap (T a)) Z A B C (s - B*hit (T a) X Z) := by
  intro L Y P hY hP h
  have hh : (hit (T a) X Z:ℝ) + finrank F (X ⊓ Z.comap (T a) : Submodule F V) =
      finrank F X := by exact_mod_cast hit_add (T a) X Z
  linarith only [f L Y P (hY.trans inf_le_left) hP h,congrArg (B * ·) hh]

omit [FiniteDimensional F U] in
theorem Floor.right (f : Floor T X Z A B C s) (a : U) :
    Floor T X (Z ⊔ X.map (T a)) A B C (s - C*hit (T a) X Z) := by
  intro L Y P hY hP h
  have hh : (finrank F (Z ⊔ X.map (T a) : Submodule F W):ℝ) =
      finrank F Z + (hit (T a) X Z:ℝ) := by exact_mod_cast hit_eq (T a) X Z
  linarith only [f L Y P hY (le_sup_left.trans hP) h,congrArg (C * ·) hh]

def restricted (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) :=
  (T.compl₂ X.subtype).compr₂ Z.mkQ

omit [FiniteDimensional F W] [FiniteDimensional F U] in
theorem hit_zero_iff (a : U) :
    hit (T a) X Z = 0 ↔ a ∈ LinearMap.ker (restricted T X Z) := by
  rw [← null_dim, LinearMap.mem_ker, ← LinearMap.range_eq_bot]
  exact Submodule.finrank_eq_zero

omit [FiniteDimensional F V] [FiniteDimensional F W] [FiniteDimensional F U] in
theorem kernel_maps (u : U) (h : u ∈ LinearMap.ker (restricted T X Z)) :
    X.map (T u) ≤ Z := by
  rintro _ ⟨v,hv,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero Z).mp
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp h) (⟨v,hv⟩ : X)

omit [FiniteDimensional F V] [FiniteDimensional F W] [FiniteDimensional F U] in
theorem Floor.kernel (f : Floor T X Z A B C s) :
    s ≤ A * finrank F (U ⧸ LinearMap.ker (restricted T X Z)) := by
  simpa using f _ X Z le_rfl le_rfl kernel_maps

variable [Fintype F] [Fintype U]
def bits (F : Type) [Fintype F] : ℝ := Real.log (Fintype.card F) / Real.log 2

omit [Field F] in
theorem bits_pow (h : 0 < (Fintype.card F:ℝ)) :
    (2:ℝ) ^ bits F = Fintype.card F := by
  rw [bits,Real.rpow_def_of_pos (by norm_num)]
  rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',Real.exp_log h]

theorem bits_pos (F : Type) [Field F] [Fintype F] : 0 < bits F :=
  div_pos (Real.log_pos (by exact_mod_cast Fintype.one_lt_card)) (Real.log_pos (by norm_num))

def zeroMass (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) :=
  av fun u => if hit (T u) X Z = 0 then (1:ℝ) else 0

omit [FiniteDimensional F V] [FiniteDimensional F W] [Fintype F] [FiniteDimensional F U] in
theorem zeroMass_nn (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) :
    0 ≤ zeroMass T X Z := by unfold zeroMass av; positivity

omit [FiniteDimensional F W] in
theorem zeroMass_pow (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) :
    zeroMass T X Z = (1/2:ℝ) ^ (bits F * finrank F (U ⧸ LinearMap.ker (restricted T X Z))) := by
  let K := LinearMap.ker (restricted T X Z)
  have he : zeroMass T X Z = (Fintype.card K:ℝ) / Fintype.card U := by
    unfold zeroMass av
    simp_rw [hit_zero_iff]
    congr 1
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Fintype.card_subtype (fun u => u ∈ K)).symm
  rw [he,spacecard (F:=F) (V:=K),spacecard (F:=F) (V:=U),Nat.cast_pow,Nat.cast_pow,
    Real.rpow_mul_natCast (by norm_num),one_div,Real.inv_rpow (by norm_num),
    bits_pow (F:=F) (by positivity),inv_pow,← one_div,div_eq_div_iff (by positivity) (by positivity)]
  rw [one_mul,← pow_add,add_comm]
  exact congrArg ((Fintype.card F:ℝ) ^ ·) K.finrank_quotient_add_finrank

omit [FiniteDimensional F W] in
theorem Floor.zero (f : Floor T X Z (bits F) B C s) (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    zeroMass T X Z ≤ hh y ^ s := by
  rw [zeroMass_pow]
  exact (Real.rpow_le_rpow (by norm_num) (by unfold hh; linarith : 1/2 ≤ hh y)
    (mul_nonneg (bits_pos F).le (Nat.cast_nonneg _))).trans
    (Real.rpow_le_rpow_of_exponent_ge (hh_pos hy) (hh_le hy1) f.kernel)

end
end ThreeSlices
