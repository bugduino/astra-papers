import Agreement.Counting
import Agreement.Factors
import Agreement.RowAverage

namespace Agreement
noncomputable section
open Finset Module
open scoped Matrix Classical
variable {F : Type} [Field F] [Fintype F] {n r : ℕ}

abbrev UnitsPair (F : Type) [Field F] (n : ℕ) := (Mat F n)ˣ × (Mat F n)ˣ
def move (p : UnitsPair F n) (Z : Mat F n) := p.1.val * Z * p.2.valᵀ

def fits (W : Submodule F (Mat F n)) (x : Rect F n r × Rect F n r) :=
  Function.Injective (Matrix.toLin' x.2) ∧ x.1*x.2ᵀ ∈ W

theorem fiber_size (W : Submodule F (Mat F n)) (B : Rect F n r)
    (hi : Function.Injective (Matrix.toLin' B)) :
    #{A | fits W (A,B)} ≤ Fintype.card F ^ finrank F (rowSlice W (Matrix.toLin' B)) := by
  let T := rowSlice W (Matrix.toLin' B)
  let f : {A // fits W (A,B)} → T := fun A => ⟨A.val*Bᵀ,rows_of_mul W _ _ A.property.2⟩
  have inj : Function.Injective f := by
    intro A D h
    exact Subtype.ext (mul_frame_inj B hi (congrArg Subtype.val h))
  have h := Nat.card_le_card_of_injective f inj
  rw [Module.natCard_eq_pow_finrank (V:=T) (K:=F),Nat.card_eq_fintype_card,
    Fintype.card_subtype,Nat.card_eq_fintype_card] at h
  exact h

theorem pair_count (W : Submodule F (Mat F n)) (hn : 0 < (n:ℝ)) :
    (#{x : Rect F n r × Rect F n r | fits W x} : ℝ) ≤
      ((r:ℝ)+1)*4* Q F ^ (r*n) * Q F ^ ((r:ℝ)*finrank F W/n) := by
  let e : Rect F n r ≃ Arrows F r n := Matrix.toLin'.toEquiv
  letI : Fintype (Arrows F r n) := Fintype.ofEquiv _ e
  have h := slices (r:=r) W hn
  rw [sum_filter,← Equiv.sum_comp e] at h
  rw [product_count (fun A B : Rect F n r => fits W (A,B)), Nat.cast_sum]
  refine le_trans (sum_le_sum ?_) h
  intro B _
  split_ifs with hB
  · unfold Q
    exact_mod_cast fiber_size W B hB
  · have hh : ¬ Function.Injective (Matrix.toLin' B) := hB
    simp [fits,hh]

def actionPair (A B : Rect F n r) : (Mat F n × Mat F n) →+ (Rect F n r × Rect F n r) where
  toFun p := (p.1*A,p.2*B)
  map_zero' := by simp
  map_add' := by intro x y; simp [Matrix.add_mul]

omit [Fintype F] in
theorem pair_surj (A B : Rect F n r) (ha : Function.Injective (Matrix.toLin' A))
    (hb : Function.Injective (Matrix.toLin' B)) : Function.Surjective (actionPair A B) := by
  obtain ⟨L,hL⟩ := retraction A ha
  obtain ⟨R,hR⟩ := retraction B hb
  rintro ⟨C,D⟩
  refine ⟨(C*L,D*R),?_⟩
  change (C*L*A,D*R*B) = (C,D)
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hL,hR,Matrix.mul_one,Matrix.mul_one]

theorem good_injection (W : Submodule F (Mat F n)) (A B : Rect F n r)
    (hb : Function.Injective (Matrix.toLin' B)) :
    #{p : UnitsPair F n | move p (A*Bᵀ) ∈ W} ≤
      #{p | fits W (actionPair A B p)} := by
  apply card_le_card_of_injOn (fun p => (p.1.val,p.2.val))
  · intro p hp
    have h : p.1.val*(A*Bᵀ)*p.2.valᵀ ∈ W := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change Function.Injective (Matrix.toLin' (p.2.val*B)) ∧ p.1.val*A*(p.2.val*B)ᵀ ∈ W
    rw [Matrix.toLin'_mul,Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc p.1.val A]
    have hi : Function.Injective (Matrix.toLin' p.2.val) :=
      Matrix.mulVec_injective_iff_isUnit.mpr p.2.isUnit
    exact ⟨hi.comp hb,h⟩
  · intro p _ q _ e
    exact Prod.ext (Units.ext (congrArg Prod.fst e)) (Units.ext (congrArg Prod.snd e))

theorem units_fraction (F : Type) [Field F] [Fintype F] (n : ℕ) :
    (Fintype.card (Mat F n × Mat F n):ℝ) ≤ 16 * Fintype.card (UnitsPair F n) := by
  have h := units_bound F n
  rw [Nat.card_eq_fintype_card] at h
  have hs := Nat.mul_le_mul h h
  unfold UnitsPair
  rw [Fintype.card_prod,Fintype.card_prod,rect_card]
  norm_cast
  convert hs using 1
  ring

/-- Fixed rank test under two uniformly random invertible changes.
The right coordinate is transposed so that the dual action below is simple. -/
theorem move_bound (W : Submodule F (Mat F n)) (hn : 0 < (n:ℝ)) (Z : Mat F n)
    (hr : Z.rank = r) :
    (#{p : UnitsPair F n | move p Z ∈ W} : ℝ) ≤
      Fintype.card (UnitsPair F n) * (64*((r:ℝ)+1) *
        Q F ^ ((r:ℝ)*finrank F W/n - r*n)) := by
  obtain ⟨A,B,ha,hb,hZ⟩ := factors Z hr
  let U := (Fintype.card (UnitsPair F n) : ℝ)
  let R := Q F ^ (r*n)
  let K := Q F ^ ((r:ℝ)*finrank F W/n)
  have pq : 0 < Q F := lt_trans zero_lt_one (field_gt F)
  have pr : 0 < R := by unfold R; positivity
  have pk : 0 < K := by unfold K; positivity
  have h := push_count _ (pair_surj A B ha hb) (fits W)
  rw [Fintype.card_prod,rect_card,Nat.cast_mul,Nat.cast_pow] at h
  have he : Q F ^ ((r:ℝ)*finrank F W/n - r*n) = K/R := by
    rw [Real.rpow_sub pq,← Nat.cast_mul r n,Real.rpow_natCast]
  rw [hZ,he]
  refine le_of_mul_le_mul_left ?_ (mul_pos pr pr)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (good_injection W A B hb)) (mul_pos pr pr).le
    _ = _ := h
    _ ≤ 16 * U * (((r:ℝ)+1)*4*R*K) :=
      mul_le_mul (units_fraction F n) (pair_count W hn) (by positivity) (by unfold U; positivity)
    _ = _ := by
      change _ = R*R*(U*(64*((r:ℝ)+1)*(K/R)))
      field_simp
      ring
end
end Agreement
