import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace ThreeSlices
noncomputable section
open Finset Module



open scoped Classical


variable {F V W U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
  [FiniteDimensional F V] [FiniteDimensional F W]

def hit (A : V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) : ℕ :=
  finrank F X - finrank F (X ⊓ Z.comap A : Submodule F V)

omit [FiniteDimensional F W] in
theorem null_dim (A : V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) :
    finrank F (LinearMap.range (Z.mkQ.comp (A.comp X.subtype))) = hit A X Z := by
  let g := Z.mkQ.comp (A.comp X.subtype)
  have he : (LinearMap.ker g).map X.subtype = X ⊓ Z.comap A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property, (Submodule.Quotient.mk_eq_zero Z).mp (LinearMap.mem_ker.mp hy)⟩
    · rintro ⟨hx,hz⟩
      exact ⟨⟨x,hx⟩, LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero Z).mpr hz), rfl⟩
  have hh := g.finrank_range_add_finrank_ker
  change finrank F (LinearMap.range g) = finrank F X - finrank F (X ⊓ Z.comap A : Submodule F V)
  rw [← he, Submodule.finrank_map_subtype_eq]
  omega

theorem hit_eq (A : V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) :
    finrank F (Z ⊔ X.map A : Submodule F W) = finrank F Z + hit A X Z := by
  let Y := Z ⊔ X.map A
  have he : LinearMap.range (Z.mkQ.comp ((LinearMap.id : W →ₗ[F] W).comp Y.subtype)) =
      LinearMap.range (Z.mkQ.comp (A.comp X.subtype)) := by
    ext w
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,hz,_,⟨x,hx,rfl⟩,hy⟩ := Submodule.mem_sup.mp y.property
      refine ⟨⟨x,hx⟩,?_⟩
      change Z.mkQ (A x) = Z.mkQ (y:W)
      rw [← hy, map_add, show Z.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero Z).mpr hz, zero_add]
    · rintro ⟨x,rfl⟩
      exact ⟨⟨A x,Submodule.mem_sup_right (Submodule.mem_map_of_mem x.property)⟩, rfl⟩
  have he := congrArg (fun P : Submodule F (W ⧸ Z) => finrank F P) he
  dsimp only at he
  rw [null_dim, null_dim] at he
  unfold hit at he
  rw [Submodule.comap_id, inf_eq_right.mpr (show Z ≤ Y from le_sup_left)] at he
  have h := Submodule.finrank_mono (show Z ≤ Y from le_sup_left)
  change finrank F Y = _
  unfold hit
  omega

omit [FiniteDimensional F W] in
theorem hit_add (A : V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) :
    hit A X Z + finrank F (X ⊓ Z.comap A : Submodule F V) = finrank F X :=
  Nat.sub_add_cancel (Submodule.finrank_mono inf_le_left)

omit [FiniteDimensional F W] in
theorem overlap (A B : V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) :
    hit A X Z + hit B X (Z ⊔ X.map A) + hit (B+A) (X ⊓ Z.comap A) Z ≤
      hit B X Z + hit (B+A) X Z := by
  let L := X ⊓ Z.comap B
  let M := X ⊓ Z.comap (B+A)
  let N := X ⊓ Z.comap A
  have he : L ⊓ M = N ⊓ Z.comap (B+A) := by
    ext x
    constructor
    · rintro ⟨⟨hx,hb⟩,_,hs⟩
      change B x ∈ Z at hb
      change B x + A x ∈ Z at hs
      exact ⟨⟨hx,(Z.add_mem_iff_right hb).mp hs⟩,hs⟩
    · rintro ⟨⟨hx,ha⟩,hs⟩
      change A x ∈ Z at ha
      change B x + A x ∈ Z at hs
      exact ⟨⟨hx,(Z.add_mem_iff_left ha).mp hs⟩,hx,hs⟩
  have hi : L ⊔ M ≤ X ⊓ (Z ⊔ X.map A).comap B := by
    apply sup_le
    · exact inf_le_inf_left X (Submodule.comap_mono le_sup_left)
    · rintro x ⟨hx,hs⟩
      change B x + A x ∈ Z at hs
      refine ⟨hx,Submodule.mem_sup.mpr ⟨_,hs, -A x, (X.map A).neg_mem
        (Submodule.mem_map_of_mem hx), ?_⟩⟩
      change B x + A x + -A x = B x
      abel
  have h := Submodule.finrank_sup_add_finrank_inf_eq L M
  rw [he] at h
  have hk := Submodule.finrank_mono hi
  have h1 := hit_add A X Z
  have h2 := hit_add B X (Z ⊔ X.map A)
  have h3 := hit_add (B+A) N Z
  have h4 := hit_add B X Z
  have h5 := hit_add (B+A) X Z
  dsimp only [L,M,N] at h hk h3
  omega

variable [Fintype U]
def energy (T : U →ₗ[F] V →ₗ[F] W) (X : Submodule F V) (Z : Submodule F W) : ℝ :=
  ∑ u, (hit (T u) X Z : ℝ)

omit [FiniteDimensional F V] [FiniteDimensional F W] in
theorem shift (T : U →ₗ[F] V →ₗ[F] W) (a : U) (X : Submodule F V) (Z : Submodule F W) :
    (∑ u, (hit (T u + T a) X Z : ℝ)) = energy T X Z := by
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro x
  change (hit (T x + T a) X Z : ℝ) = hit (T (x+a)) X Z
  rw [map_add]

omit [FiniteDimensional F W] in
theorem pivot_sum (T : U →ₗ[F] V →ₗ[F] W) (a : U) (X : Submodule F V) (Z : Submodule F W) :
    (Fintype.card U:ℝ) * hit (T a) X Z + energy T X (Z ⊔ X.map (T a)) +
    energy T (X ⊓ Z.comap (T a)) Z ≤ 2 * energy T X Z := by
  have hh : ∀ u : U, (hit (T a) X Z : ℝ) + hit (T u) X (Z ⊔ X.map (T a)) +
      hit (T u+T a) (X ⊓ Z.comap (T a)) Z ≤ hit (T u) X Z + (hit (T u+T a) X Z:ℝ) := by
    intro u
    exact_mod_cast overlap (T a) (T u) X Z
  have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hh u)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, shift T a, shift T a] at h
  rw [two_mul]
  exact h

theorem weighted_drop (a b k e x z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : k+z+x ≤ 2*e) :
    a*k+(a+b)*x ≤ (a+b)*e ∨ b*k+(a+b)*z ≤ (a+b)*e := by
  by_contra! hbad
  linarith [mul_nonneg (add_nonneg ha hb) (sub_nonneg.mpr h)]

set_option maxHeartbeats 1200000 in
theorem trim (T : U →ₗ[F] V →ₗ[F] W) (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (X : Submodule F V) (Z : Submodule F W) :
    ∃ (Y : Submodule F V) (P : Submodule F W), (∀ u, Y.map (T u) ≤ P) ∧
      (Fintype.card U:ℝ) * (b*((finrank F X:ℝ)-finrank F Y) +
        c*((finrank F P:ℝ)-finrank F Z)) ≤ (b+c)*energy T X Z := by
  by_cases he : ∀ u, X.map (T u) ≤ Z
  · refine ⟨X,Z,he,?_⟩
    simp only [sub_self, mul_zero, add_zero]
    unfold energy
    positivity
  push_neg at he
  obtain ⟨a,ha⟩ := he
  have hh := pivot_sum T a X Z
  have hx := hit_add (T a) X Z
  have hz := hit_eq (T a) X Z
  have hg := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left (fun h => ha (le_sup_right.trans h.ge)) :
    Z < Z ⊔ X.map (T a))
  have hr : (hit (T a) X Z : ℝ) + finrank F (X ⊓ Z.comap (T a) : Submodule F V) =
      finrank F X := by exact_mod_cast hx
  have hp : (finrank F (Z ⊔ X.map (T a) : Submodule F W) : ℝ) =
      finrank F Z + (hit (T a) X Z : ℝ) := by exact_mod_cast hz
  rcases weighted_drop b c _ _ _ _ hb hc hh with h|h
  · obtain ⟨Y,P,hy,hw⟩ := trim T b c hb hc (X ⊓ Z.comap (T a)) Z
    refine ⟨Y,P,hy,?_⟩
    rw [← hr]
    linarith only [h,hw]
  · obtain ⟨Y,P,hy,hw⟩ := trim T b c hb hc X (Z ⊔ X.map (T a))
    refine ⟨Y,P,hy,?_⟩
    rw [hp] at hw
    linarith only [h,hw]
termination_by finrank F X + (finrank F W - finrank F Z)
decreasing_by
  all_goals
    have := (Z ⊔ X.map (T a) : Submodule F W).finrank_le
    omega

def rk (A : V →ₗ[F] W) : ℕ := finrank F (LinearMap.range A)

omit [FiniteDimensional F W] in
theorem hit_full (A : V →ₗ[F] W) : hit A ⊤ ⊥ = rk A := by
  rw [hit, top_inf_eq, Submodule.comap_bot, finrank_top, rk]
  have h := A.finrank_range_add_finrank_ker
  omega

variable [Fintype F] [Fintype V] [FiniteDimensional F U]

def vol (A : V →ₗ[F] W) : ℝ := ∑ x, if A x = 0 then (1:ℝ) else 0

def mass (T : U →ₗ[F] V →ₗ[F] W) : ℝ := ∑ u, vol (T u)

def arank (T : U →ₗ[F] V →ₗ[F] W) : ℝ :=
  Real.log ((Fintype.card U:ℝ) * Fintype.card V / mass T) / Real.log (Fintype.card F)

omit [Fintype F] [FiniteDimensional F W] [FiniteDimensional F V] in
theorem vol_sum (A : V →ₗ[F] W) (f : V → ℝ) :
    (∑ x, if A x = 0 then f x else 0) = ∑ x : LinearMap.ker A, f x := by
  rw [← sum_filter]
  exact sum_subtype _ (p := fun v => v ∈ LinearMap.ker A) (fun v => by simp) f

omit [Fintype F] [FiniteDimensional F W] [FiniteDimensional F V] in
theorem vol_ker (A : V →ₗ[F] W) :
    vol A = (Fintype.card (LinearMap.ker A):ℝ) := by
  unfold vol
  rw [vol_sum A (fun _ => 1)]
  simp

omit [Fintype F] [FiniteDimensional F W] [FiniteDimensional F V] in
theorem vol_pos (A : V →ₗ[F] W) : 0 < vol A := by
  rw [vol_ker]
  positivity

theorem spacecard : Fintype.card V = Fintype.card F ^ finrank F V := by
  have hh := Fintype.card_congr (finBasis F V).equivFun.toEquiv
  simpa using hh

omit [FiniteDimensional F W] in
theorem cardinal (A : V →ₗ[F] W) :
    vol A * (Fintype.card F:ℝ)^rk A = Fintype.card V := by
  rw [vol_ker, spacecard (F:=F) (V:=LinearMap.ker A), spacecard (F:=F) (V:=V)]
  rw [Nat.cast_pow, Nat.cast_pow, ← pow_add, add_comm, rk, A.finrank_range_add_finrank_ker]

omit [Fintype F] [FiniteDimensional F W] [FiniteDimensional F V] [FiniteDimensional F U] in
theorem mass_pos (T : U →ₗ[F] V →ₗ[F] W) : 0 < mass T :=
  sum_pos (fun _ _ => vol_pos _) univ_nonempty

omit [Fintype F] [FiniteDimensional F W] [FiniteDimensional F V] [FiniteDimensional F U] in
theorem mass_flip (T : U →ₗ[F] V →ₗ[F] W) : mass T.flip = mass T := by
  unfold mass vol
  simp only [LinearMap.flip_apply]
  rw [sum_comm]

omit [FiniteDimensional F W] [FiniteDimensional F V] [FiniteDimensional F U] in
theorem arank_flip (T : U →ₗ[F] V →ₗ[F] W) : arank T.flip = arank T := by
  rw [arank, mass_flip, mul_comm, arank]

theorem tangent (w u v m q : ℝ) (k : ℕ) (hw : 0 < w) (hu : 0 < u)
    (hv : 0 < v) (hm : 0 < m) (hq : 0 < q) (hk : w*q^k = v) :
    w*(k*Real.log q - Real.log (u*v/m)) ≤ m/u-w := by
  have he : m/(u*w) = q^k/(u*v/m) := by
    field_simp
    rw [← hk]
    ring
  have hl := Real.log_le_sub_one_of_pos (show 0 < m / (u*w) by positivity)
  conv_lhs at hl => rw [he, Real.log_div (by positivity) (by positivity), Real.log_pow]
  apply (mul_le_mul_of_nonneg_left hl hw.le).trans_eq
  field_simp
  ring

omit [FiniteDimensional F W] [FiniteDimensional F U] in
theorem averaged (T : U →ₗ[F] V →ₗ[F] W) :
    ∑ u, vol (T u) * rk (T u) ≤ mass T * arank T := by
  have hu : 0 < (Fintype.card U:ℝ) := by positivity
  have hq : 1 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hh := sum_le_sum (s:=univ) (fun u (_ : u ∈ univ) =>
    tangent (vol (T u)) (Fintype.card U) (Fintype.card V) (mass T) (Fintype.card F)
      (rk (T u)) (vol_pos _) hu (by positivity) (mass_pos T) (by positivity)
      (cardinal (T u)))
  simp only [mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul,
    sum_const, card_univ, nsmul_eq_mul] at hh
  rw [mul_div_cancel₀ _ hu.ne'] at hh
  unfold arank
  rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos hq)]
  unfold mass at *
  linarith

def fiberSum (T : U →ₗ[F] V →ₗ[F] W) (v : V) : ℝ :=
  ∑ u : LinearMap.ker (T.flip v), (rk (T u) : ℝ)

omit [Fintype F] [FiniteDimensional F W] [FiniteDimensional F V] [FiniteDimensional F U] in
theorem double_count (T : U →ₗ[F] V →ₗ[F] W) :
    ∑ v, fiberSum T v = ∑ u, vol (T u) * rk (T u) := by
  unfold fiberSum vol
  simp_rw [← vol_sum (T.flip _) (fun u => (rk (T u) : ℝ)), LinearMap.flip_apply, sum_mul]
  rw [sum_comm]
  simp

omit [FiniteDimensional F W] in
theorem select_fiber (T : U →ₗ[F] V →ₗ[F] W) (a s : ℝ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ∃ v, a*(vol (T.flip v) * rk (T.flip v)) + s*fiberSum T v ≤
      vol (T.flip v)*((a+s)*arank T) := by
  have hh := averaged T.flip
  rw [mass_flip, arank_flip] at hh
  have he : (∑ v, (a*(vol (T.flip v) * rk (T.flip v)) + s*fiberSum T v)) ≤
      ∑ v, vol (T.flip v)*((a+s)*arank T) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, double_count, ← sum_mul]
    change _ ≤ mass T.flip * _
    rw [mass_flip]
    linarith only [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_left (averaged T) hs]
  obtain ⟨v,_,h⟩ := Finset.exists_le_of_sum_le univ_nonempty he
  exact ⟨v,h⟩

theorem weighted (T : U →ₗ[F] V →ₗ[F] W) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ (L : Submodule F U) (Y : Submodule F V) (P : Submodule F W),
      (∀ u ∈ L, Y.map (T u) ≤ P) ∧
      a*((finrank F U:ℝ)-finrank F L) +
      b*((finrank F V:ℝ)-finrank F Y) + c*(finrank F P:ℝ) ≤
      (a+b+c)*arank T := by
  obtain ⟨v,hv⟩ := select_fiber T a (b+c) ha (add_nonneg hb hc)
  let L := LinearMap.ker (T.flip v)
  let G := T.comp L.subtype
  obtain ⟨Y,P,hy,hw⟩ := trim G b c hb hc ⊤ ⊥
  refine ⟨L,Y,P,fun u hu => hy ⟨u,hu⟩,?_⟩
  have he : energy G ⊤ ⊥ = fiberSum T v := by
    unfold energy fiberSum
    simp_rw [hit_full]
    rfl
  rw [he, finrank_top, finrank_bot, Nat.cast_zero, sub_zero] at hw
  have hr : (rk (T.flip v):ℝ) + finrank F L = finrank F U := by
    exact_mod_cast (T.flip v).finrank_range_add_finrank_ker
  have hvp : 0 < (Fintype.card L:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hvp
  rw [vol_ker] at hv
  change a*((Fintype.card L:ℝ) * _) + _ ≤ (Fintype.card L:ℝ) * _ at hv
  rw [← hr]
  linarith only [hv,hw]

theorem three (T : U →ₗ[F] V →ₗ[F] W) :
    ∃ (L : Submodule F U) (Y : Submodule F V) (P : Submodule F W),
      (∀ u ∈ L, Y.map (T u) ≤ P) ∧
      ((finrank F U:ℝ)-finrank F L) +
      ((finrank F V:ℝ)-finrank F Y) + (finrank F P:ℝ) ≤ 3*arank T := by
  simpa only [one_mul, show (1:ℝ)+1+1=3 by norm_num] using
    weighted T 1 1 1 zero_le_one zero_le_one zero_le_one

def Slices (T : U →ₗ[F] V →ₗ[F] W) (m n k : ℕ) : Prop :=
  ∃ (l : Fin m → U →ₗ[F] F) (A : Fin m → V →ₗ[F] W)
    (r : Fin n → V →ₗ[F] F) (B : Fin n → U →ₗ[F] W)
    (f : Fin k → U →ₗ[F] V →ₗ[F] F) (z : Fin k → W),
    ∀ x y, (T x) y = (∑ i, l i x • A i y) +
      (∑ i, r i y • B i x) + (∑ i, f i x y • z i)

omit [Fintype F] [Fintype U] [Fintype V] in
set_option maxHeartbeats 1500000 in
theorem decomposition (T : U →ₗ[F] V →ₗ[F] W)
    (L : Submodule F U) (Y : Submodule F V) (P : Submodule F W)
    (hy : ∀ u ∈ L, Y.map (T u) ≤ P) :
    Slices T (finrank F (U ⧸ L)) (finrank F (V ⧸ Y)) (finrank F P) := by
  obtain ⟨lx,hl⟩ := L.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr L.mkQ_surjective)
  obtain ⟨ry,hr⟩ := Y.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr Y.mkQ_surjective)
  obtain ⟨pj,hp⟩ := P.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr P.subtype_injective)
  let A := finBasis F (U ⧸ L)
  let B := finBasis F (V ⧸ Y)
  let C := finBasis F P
  let dx := LinearMap.id - lx.comp L.mkQ
  let dy := LinearMap.id - ry.comp Y.mkQ
  refine ⟨fun i => (A.coord i).comp L.mkQ, fun i => T (lx (A i)),
    fun i => (B.coord i).comp Y.mkQ, fun i => (T.flip (ry (B i))).comp dx,
    fun i => ((T.comp dx).compl₂ dy).compr₂ ((C.coord i).comp pj),
    fun i => P.subtype (C i), ?_⟩
  intro x y
  have hx : dx x ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (x - lx (L.mkQ x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hl, LinearMap.id_apply, sub_self]
  have hy' : dy y ∈ Y := by
    apply (Submodule.Quotient.mk_eq_zero Y).mp
    change Y.mkQ (y - ry (Y.mkQ y)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hr, LinearMap.id_apply, sub_self]
  have hz : T (dx x) (dy y) ∈ P :=
    hy _ hx (Submodule.mem_map_of_mem hy')
  have hp' : P.subtype (pj (T (dx x) (dy y))) = T (dx x) (dy y) := by
    let z : P := ⟨_,hz⟩
    change P.subtype ((pj.comp P.subtype) z) = P.subtype z
    rw [hp, LinearMap.id_apply]
  have ha := congrArg (fun u => T (lx u) y) (A.sum_repr (L.mkQ x))
  have hb := congrArg (fun v => T (dx x) (ry v)) (B.sum_repr (Y.mkQ y))
  have hc := congrArg (fun w => P.subtype w) (C.sum_repr (pj (T (dx x) (dy y))))
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at ha hb hc
  change T x y = (∑ i, (A.repr (L.mkQ x)) i • T (lx (A i)) y) +
    (∑ i, (B.repr (Y.mkQ y)) i • T (dx x) (ry (B i))) +
    (∑ i, (C.repr (pj (T (dx x) (dy y)))) i • P.subtype (C i))
  rw [ha,hb,hc,hp']
  change T x y = T (lx (L.mkQ x)) y + T (x-lx (L.mkQ x)) (ry (Y.mkQ y)) +
    T (x-lx (L.mkQ x)) (y-ry (Y.mkQ y))
  simp only [map_sub, LinearMap.sub_apply]
  abel

theorem slice_bound_weighted (T : U →ₗ[F] V →ₗ[F] W) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∃ m n k : ℕ, Slices T m n k ∧
      a*m + b*n + c*k ≤ (a+b+c)*arank T := by
  obtain ⟨L,Y,P,hy,hw⟩ := weighted T a b c ha hb hc
  refine ⟨_,_,_,decomposition T L Y P hy,?_⟩
  have hx : (finrank F (U ⧸ L):ℝ) + finrank F L = finrank F U := by
    exact_mod_cast L.finrank_quotient_add_finrank
  have hz : (finrank F (V ⧸ Y):ℝ) + finrank F Y = finrank F V := by
    exact_mod_cast Y.finrank_quotient_add_finrank
  rw [← hx, ← hz, add_sub_cancel_right, add_sub_cancel_right] at hw
  exact hw

theorem slice_bound (T : U →ₗ[F] V →ₗ[F] W) :
    ∃ m n k : ℕ, Slices T m n k ∧
      ((m+n+k:ℕ):ℝ) ≤ 3 * arank T := by
  simpa only [one_mul, Nat.cast_add, show (1:ℝ)+1+1=3 by norm_num] using
    slice_bound_weighted T 1 1 1 zero_le_one zero_le_one zero_le_one

end
end ThreeSlices
