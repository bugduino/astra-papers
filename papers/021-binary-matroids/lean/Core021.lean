import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Real.Sqrt

import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology

namespace StrictRank
noncomputable section
open Finset Module LinearMap Matrix
open scoped Classical Matrix

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]


def level (u : α → ℝ) (C : β → Finset α) : ℝ :=
  ∑ i, min 0 (∑ x ∈ C i, u x)

/-- A dual observer can fail on fewer than the extraction threshold.
Using a finite level also permits a compact coefficient box in the primal. -/
theorem level_small (C : β → Finset α) (H : ℕ)
    (extract : ∀ s : Finset α, H ≤ s.card → ∃ i, (C i).Nonempty ∧ C i ⊆ s)
    (u : α → ℝ) :
    level u C ≤ 0 ∧ (univ.filter fun x => u x < level u C).card ≤ H := by
  have neg : ∀ i, min 0 (∑ x ∈ C i, u x) ≤ 0 := fun _ => min_le_left _ _
  have hn : level u C ≤ 0 := sum_nonpos fun i _ => neg i
  refine ⟨hn, ?_⟩
  by_contra! h
  obtain ⟨i,hi,hs⟩ := extract _ h.le
  have le : level u C ≤ ∑ x ∈ C i, u x := by
    have e : -min 0 (∑ x ∈ C i, u x) ≤ ∑ j, -min 0 (∑ x ∈ C j, u x) :=
      single_le_sum (f:=fun j => -min 0 (∑ x ∈ C j, u x))
        (fun j _ => neg_nonneg.mpr (neg j)) (mem_univ i)
    rw [sum_neg_distrib] at e
    exact (neg_le_neg_iff.mp e).trans (min_le_right _ _)
  have st : ∀ x ∈ C i, u x < level u C := fun _ hx => (mem_filter.mp (hs hx)).2
  obtain ⟨x,hx⟩ := hi
  have aux : -u x ≤ ∑ y ∈ C i, -u y :=
    single_le_sum (f:=fun t => -u t)
      (fun y hy => neg_nonneg.mpr ((st y hy).le.trans hn)) hx
  rw [sum_neg_distrib] at aux
  exact (not_le.mpr (st x hx)) (le.trans (neg_le_neg_iff.mp aux))

/-- Remove at most K units of mass. No change of normalization. -/
def boxW (α : Type*) [Fintype α] (K : ℕ) : Set (α → ℝ) :=
  Set.Icc 0 (fun _ => 1) ∩ {w | (Fintype.card α : ℝ) - K ≤ ∑ x, w x}

theorem boxes (α : Type*) [Fintype α] (K : ℕ) :
    IsCompact (boxW α K) ∧ Convex ℝ (boxW α K) := by
  constructor
  · exact isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_finset_sum _ (fun x _ =>
      continuous_apply x)))
  · apply (convex_Icc _ _).inter
    intro x hx y hy a b ha hb h
    change (Fintype.card α : ℝ) - K ≤ ∑ i, x i at hx
    change (Fintype.card α : ℝ) - K ≤ ∑ i, y i at hy
    change (Fintype.card α : ℝ) - K ≤ ∑ i, (a • x + b • y) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    exact le_trans (by rw [← add_mul, h, one_mul])
      (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))

theorem commonGood  (η : ι → α → ℝ) (c : ι → ℝ) (H : ℕ)
    (small : ∀ j, (univ.filter fun x => η j x < c j).card ≤ H) :
    ∃ w ∈ boxW α (Fintype.card ι * H), ∀ j x, w x ≠ 0 → c j ≤ η j x := by
  let G := (univ.biUnion (fun j => univ.filter fun x => η j x < c j))ᶜ
  have bad : (univ.biUnion (fun j => univ.filter fun x => η j x < c j)).card ≤
      Fintype.card ι * H := by
    refine card_biUnion_le.trans ?_
    apply (sum_le_sum (s:=univ) (g:=fun _ => H) (fun j _ => small j)).trans
    simp
  refine ⟨fun x => if x ∈ G then 1 else 0, ⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro x
    change 0 ≤ if x ∈ G then (1:ℝ) else 0
    split <;> simp
  · intro x
    change (if x ∈ G then (1:ℝ) else 0) ≤ 1
    split <;> simp
  · change (Fintype.card α : ℝ) - _ ≤ ∑ x, if x ∈ G then (1:ℝ) else 0
    simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    rw [sub_le_iff_le_add]
    have aux : Fintype.card α ≤ G.card + Fintype.card ι * H := by
      unfold G
      rw [card_compl]
      omega
    exact_mod_cast aux
  · intro j x hw
    by_contra! hx
    have hng : x ∉ G := by
      exact fun he => mem_compl.mp he (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr
        ⟨mem_univ _,hx⟩⟩)
    simp [hng] at hw
def weighted (a : ι → α → ℝ) : (α → ℝ) →ₗ[ℝ] (ι → α → ℝ) where
  toFun w j x := w x * a j x
  map_add' x y := by ext; simp [add_mul]
  map_smul' t x := by ext; simp [mul_assoc]

def cover (C : β → Finset α) : (ι → β → ℝ) →ₗ[ℝ] (ι → α → ℝ) where
  toFun z j x := ∑ i, if x ∈ C i then z j i else 0
  map_add' x y := by
    ext j u
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' t x := by
    ext j u
    simp [mul_sum]

theorem dualTable {f : (ι → α → ℝ) →L[ℝ] ℝ} :
    ∃ u : ι → α → ℝ, ∀ A : ι → α → ℝ, f A = ∑ j, ∑ x, A j x * u j x := by
  let e (j : ι) (x : α) : ι → α → ℝ :=
    fun k y => if k=j then if y=x then 1 else 0 else 0
  refine ⟨fun j x => f (e j x), fun A => ?_⟩
  have ex : A = ∑ j, ∑ x, A j x • e j x := by
    ext k y
    simp [e, Finset.sum_apply, mul_ite, ← ite_sum_zero, eq_comm]
  calc
    _ = f (∑ j, ∑ x, A j x • e j x) := congrArg f ex
    _ = _ := by simp

theorem dualChoice
    (a u : ι → α → ℝ) (ha : ∀ j x, 0 ≤ a j x)
    (C : β → Finset α) (H : ℕ)
    (extract : ∀ s : Finset α, H ≤ s.card → ∃ i, (C i).Nonempty ∧ C i ⊆ s) :
    ∃ w ∈ boxW α (Fintype.card ι * H), ∃ z ∈ Set.Icc (0 : ι → β → ℝ) (fun j _ => 2 * ∑ x, a j x),
      (∑ j, ∑ x, cover C z j x * u j x) ≤ ∑ j, ∑ x, weighted a w j x * u j x := by
  obtain ⟨w, hw, hgood⟩ := commonGood u (fun j => level (u j) C) H
    (fun j => (level_small C H extract (u j)).2)
  let m j := 2 * ∑ x, a j x
  have mp (j : ι) : 0 ≤ m j := mul_nonneg (by norm_num) (sum_nonneg fun x _ => ha j x)
  let z : ι → β → ℝ := fun j i => if (∑ x ∈ C i, u j x) ≤ 0 then m j else 0
  refine ⟨w, hw,z, ⟨?_,?_⟩, ?_⟩
  · intro j i
    change 0 ≤ z j i
    unfold z
    split <;> simp [mp]
  · intro j i
    change z j i ≤ m j
    unfold z
    split <;> simp [mp]
  refine sum_le_sum fun j _ => ?_
  have eq : (∑ x, cover C z j x * u j x) = m j * level (u j) C := by
    change (∑ x, (∑ i, if x ∈ C i then z j i else 0) * u j x) = _
    simp only [sum_mul]
    rw [sum_comm]
    unfold level
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [ite_mul,zero_mul,← sum_filter]
    rw [show (univ.filter fun x => x ∈ C i) = C i by ext; simp, ← mul_sum]
    by_cases h : (∑ x ∈ C i, u j x) ≤ 0
    · simp [z,h,min_eq_right h]
    · simp [z,h,min_eq_left (le_of_not_ge h)]
  rw [eq]
  have hl := (level_small C H extract (u j)).1
  change (2 * ∑ x, a j x) * _ ≤ _
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro x _
  change 2 * a j x * _ ≤ w x * a j x * u j x
  have wn : 0 ≤ w x := hw.1.1 x
  have wu : w x ≤ 2 := le_trans (hw.1.2 x) (by norm_num : (1:ℝ) ≤ 2)
  apply (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right wu (ha j x)) hl).trans
  by_cases hx : w x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hgood j x hx) (mul_nonneg wn (ha j x))
/-- Single simultaneous reweighting, even for arbitrarily small or zero entries. -/
theorem oneWeight
    (a : ι → α → ℝ) (ha : ∀ j x, 0 ≤ a j x)
    (C : β → Finset α) (H : ℕ)
    (extract : ∀ s : Finset α, H ≤ s.card → ∃ i, (C i).Nonempty ∧ C i ⊆ s) :
    ∃ w ∈ boxW α (Fintype.card ι * H), ∃ z : ι → β → ℝ, (∀ j i, 0 ≤ z j i) ∧
      ∀ j x, w x * a j x = ∑ i, if x ∈ C i then z j i else 0 := by
  let T := Set.Icc (0 : ι → β → ℝ) (fun j _ => 2 * ∑ x, a j x)
  have non : ¬ Disjoint (weighted a '' boxW α (Fintype.card ι * H)) ((cover C) '' T) := by
    intro hd
    have hc : IsCompact (weighted a '' boxW α (Fintype.card ι * H)) :=
      (boxes α (Fintype.card ι * H)).1.image (weighted a).continuous_of_finiteDimensional
    have hk : IsCompact ((cover C) '' T) :=
      isCompact_Icc.image (cover C).continuous_of_finiteDimensional
    obtain ⟨f,s,t,h1,h2,h3⟩ := geometric_hahn_banach_compact_closed
      ((boxes α (Fintype.card ι * H)).2.linear_image _) hc ((convex_Icc _ _).linear_image _) hk.isClosed hd
    obtain ⟨u,eu⟩ := dualTable (f:=f)
    obtain ⟨w,hw,z,hz,h⟩ := dualChoice a u ha C H extract
    rw [← eu, ← eu] at h
    exact (not_le.mpr (h1 _ ⟨w,hw,rfl⟩)) ((h2.le.trans (h3 _ ⟨z,hz,rfl⟩).le).trans h)
  obtain ⟨y,⟨w,hw,rfl⟩,⟨z,hz,h⟩⟩ := Set.not_disjoint_iff.mp non
  exact ⟨w,hw,z,fun j i => hz.1 j i,fun j x => congrFun (congrFun h.symm j) x⟩

/- Real trace estimate. -/
section
open Module LinearMap
open scoped Matrix

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem rankSection (M : Matrix α β ℝ) :
    ∃ (B : Matrix α (Fin M.rank) ℝ) (C : Matrix (Fin M.rank) β ℝ)
      (P : Matrix (Fin M.rank) α ℝ), B*C=M ∧ P*B=1 := by
  let L := Matrix.toLin' M
  let E := range L
  obtain ⟨p,hp⟩ := E.subtype.exists_leftInverse_of_injective (ker_eq_bot.mpr E.subtype_injective)
  let e : E ≃ₗ[ℝ] (Fin M.rank → ℝ) := (Module.finBasis ℝ E).equivFun
  refine ⟨toMatrix' (E.subtype.comp e.symm.toLinearMap),
    toMatrix' (e.toLinearMap.comp L.rangeRestrict), toMatrix' (e.toLinearMap.comp p), ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    ext v
    simp [L,E]
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    have hj : p (e.symm v : α → ℝ) = e.symm v := LinearMap.congr_fun hp (e.symm v)
    change e (p (e.symm v : α → ℝ)) = v
    rw [hj,e.apply_symm_apply]

theorem traceFrame (M : Matrix α α ℝ) :
    ∃ (R : Matrix α α ℝ), R*M=M ∧ Rᵀ*R=R ∧ R.trace=(M.rank : ℝ) := by
  obtain ⟨B,C,P,h,hp⟩ := rankSection M
  have hi : Function.Injective B.mulVec := by
    intro x y he
    have hu := congrArg P.mulVec he
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hp, Matrix.one_mulVec, Matrix.one_mulVec] at hu
    exact hu
  let G := Bᵀ * B
  have hg : IsUnit G.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    change Function.Injective G.mulVecLin
    rw [← LinearMap.ker_eq_bot]
    change LinearMap.ker (Bᵀ * B).mulVecLin = ⊥
    rw [Matrix.ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
    exact hi
  let D := G⁻¹ * Bᵀ
  have hb : D * B = 1 := by
    dsimp [D]
    rw [Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul G hg
  have hs : (B*D)ᵀ = B*D := by
    dsimp [D,G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
       Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose,
       Matrix.mul_assoc]
  refine ⟨B * D, ?_, ?_, ?_⟩
  · calc
      _ = (B * D) * (B * C) := congrArg (fun z : Matrix α α ℝ => (B*D)*z) h.symm
      _ = B * C := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hb, Matrix.one_mul]
      _ = M := h
  · rw [hs, Matrix.mul_assoc, ← Matrix.mul_assoc D, hb, Matrix.one_mul]
  · rw [Matrix.trace_mul_comm, hb, Matrix.trace_one, Fintype.card_fin]

theorem traceRank (M : Matrix α α ℝ) :
    M.trace^2 ≤ (M.rank : ℝ) * (∑ i, ∑ j, M i j ^ 2) := by
  obtain ⟨R,hr,hs,ht⟩ := traceFrame M
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (α × α))
    (fun p => R p.1 p.2) (fun p => M p.2 p.1)
  have he : (∑ p : α × α, R p.1 p.2 * M p.2 p.1) = M.trace := by
    rw [Fintype.sum_prod_type]
    calc
      _ = (R*M).trace := by simp [Matrix.trace, Matrix.mul_apply]
      _ = _ := by rw [hr]
  have hh : (∑ p : α × α, R p.1 p.2 ^ 2) = (M.rank : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ←ht]
    calc
      _ = (Rᵀ*R).trace := by simp [Matrix.trace, Matrix.mul_apply, pow_two]
      _ = _ := by rw [hs]
  rw [he,hh,Fintype.sum_prod_type, Finset.sum_comm] at h
  exact h

theorem hadamardPairing (R G : Matrix α α ℝ) (D : ℝ)
    (hR : Rᵀ*R = D • (1 : Matrix α α ℝ)) :
    ((∑ i, ∑ j, R i j * G i j)^2) ≤ (G.rank : ℝ) * (D * ∑ i, ∑ j, G i j ^ 2) := by
  let M := G*Rᵀ
  have ht : M.trace = (∑ i, ∑ j, R i j * G i j) := by
    simp [M,Matrix.trace,Matrix.mul_apply,mul_comm]
  have hnorm (A : Matrix α α ℝ) : (∑ i, ∑ j, A i j ^ 2) = (A*Aᵀ).trace := by
    simp [Matrix.trace,Matrix.mul_apply,pow_two]
  have hs : (∑ i, ∑ j, M i j ^ 2) = D * ∑ i, ∑ j, G i j^2 := by
    rw [hnorm,hnorm]
    unfold M
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Rᵀ,
      hR,Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [←ht,←hs]
  exact (traceRank M).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Matrix.rank_mul_le_left G Rᵀ) (by positivity))
end


section Mat
variable {K X A B Y : Type*} [Field K] [Fintype X] [Fintype A]

omit [Fintype X] in
theorem rank_add (u v : Matrix X A K) :
    (u+v).rank ≤ u.rank + v.rank := by
  let L := LinearMap.range u.mulVecLin
  let R := LinearMap.range v.mulVecLin
  have hh : LinearMap.range (u+v).mulVecLin ≤ L ⊔ R := by
    rw [Matrix.mulVecLin_add]
    intro x hx
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp hx
    exact Submodule.mem_sup.mpr ⟨_,LinearMap.mem_range.mpr ⟨y,rfl⟩,
      _,LinearMap.mem_range.mpr ⟨y,rfl⟩,rfl⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq L R
  change finrank K (LinearMap.range (u+v).mulVecLin) ≤ finrank K L + finrank K R
  rw [← he]
  exact (Submodule.finrank_mono hh).trans (Nat.le_add_right _ _)

omit [Fintype X] in
theorem rank_sum (s : Finset Y) (F : Y → Matrix X A K) :
    (∑ y ∈ s, F y).rank ≤ ∑ y ∈ s, (F y).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact (rank_add _ _).trans (Nat.add_le_add_left ih _)

end Mat

def prodM (u v : α → ℝ) : Matrix α α ℝ := Matrix.of fun x y => u x * v y

def mask (Y : Matrix α α ℝ) : Matrix α α ℝ →ₗ[ℝ] Matrix α α ℝ where
  toFun T := Matrix.of fun i j => Y i j * T i j
  map_add' T G := by ext; simp [mul_add]
  map_smul' t T := by ext; simp; ring

def score (R Y : Matrix α α ℝ) : Matrix α α ℝ →ₗ[ℝ] ℝ where
  toFun T := ∑ x, ∑ y, R x y * mask Y T x y
  map_add' T G := by simp [mul_add,sum_add_distrib]
  map_smul' t T := by
    simp [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def pays (R Y : Matrix α α ℝ) (q : ℝ) (T : Matrix α α ℝ) : Prop :=
  ∀ x y, q * |T x y| ≤ score R Y T

omit [Fintype α] in
theorem switchMask (U V : Matrix α α ℝ) : mask U V = mask V U := by
  ext
  exact mul_comm _ _

omit [Fintype α] in
theorem throughMask (U V W : Matrix α α ℝ) :
    mask U (mask V W) = mask (mask U V) W := by
  ext
  exact (mul_assoc _ _ _).symm

theorem scaledRank (a b : α → ℝ) (T : Matrix α α ℝ) :
    (mask T (prodM a b)).rank ≤ T.rank := by
  have he : mask T (prodM a b) = diagonal a * T * diagonal b := by
    ext x y
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change T x y * (a x * b y) = _
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem pays_add (R Y T U : Matrix α α ℝ) {q : ℝ} (hq : 0 ≤ q)
    (ht : pays R Y q T) (hu : pays R Y q U) : pays R Y q (T+U) := by
  intro i j
  rw [map_add,Matrix.add_apply]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hq).trans (by
    rw [mul_add]
    exact add_le_add (ht i j) (hu i j))

theorem pays_sum (R Y : Matrix α α ℝ) (T : β → Matrix α α ℝ) {q : ℝ}
    (hq : 0 ≤ q) (ht : ∀ i, pays R Y q (T i)) :
    pays R Y q (∑ i, T i) := by
  intro i j
  rw [map_sum,Matrix.sum_apply]
  exact (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hq).trans (by
    rw [mul_sum]
    exact sum_le_sum fun k _ => ht k i j)

theorem pays_smul (R Y T : Matrix α α ℝ) (q t : ℝ) (hn : 0 ≤ t)
    (ht : pays R Y q T) : pays R Y q (t • T) := by
  intro i j
  rw [map_smul,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_nonneg hn,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ht i j) hn
/-- A nonzero remainder with positive normalized pairing has high masked rank. -/
theorem rankObstruction (R Y P : Matrix α α ℝ)
    (hR : Rᵀ*R = (Fintype.card α : ℝ) • (1 : Matrix α α ℝ))
    (q h : ℝ) (hq : 0 < q) (hh : 0 ≤ h) (hb : ∀ i j, |Y i j| ≤ h)
    (hpay : pays R Y q P) (pos : 0 < score R Y P) :
    q^2 ≤ ((mask Y P).rank : ℝ) * ((Fintype.card α : ℝ)^3 * h^2) := by
  let G := mask Y P
  let s := score R Y P
  let D := (Fintype.card α : ℝ)
  have he (i j : α) : (G i j)^2 ≤ (h*(s/q))^2 := by
    have le : |P i j| ≤ s/q := (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact hpay i j)
    have upper : |G i j| ≤ h*(s/q) := by
      change |Y i j * P i j| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hb _ _) le (abs_nonneg _) hh
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) upper 2
  have eng : (∑ i, ∑ j, (G i j)^2) ≤ D*(D*(h*(s/q))^2) := by
    apply (sum_le_sum (s:=univ) (fun i _ =>
      sum_le_sum (s:=univ) (fun j _ => he i j))).trans
    simp [D]
  have hpair : s^2 ≤ (G.rank : ℝ) * (D * (D*(D*(h*(s/q))^2))) :=
    (hadamardPairing R G D hR).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left eng (by unfold D; positivity)) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (s/q)^2 by
    have : 0 < s := pos
    positivity)
  calc
    _ = s^2 := by field_simp
    _ ≤ _ := hpair
    _ = _ := by change _ = (G.rank : ℝ) * (D^3 * h^2) * (s/q)^2; ring

variable {γ : Type*} [Fintype γ]
def ind (s : Finset α) (x : α) : ℝ := if x ∈ s then 1 else 0
def cellPart (C : β → Finset α) (U V : β → ℝ)
    (Bad : γ → γ → Matrix α α ℝ) (p : β → γ) (i j : β) :=
  (U i * V j) • (prodM (ind (C i)) (ind (C j)) -
    mask (Bad (p i) (p j)) (prodM (ind (C i)) (ind (C j))))

def groupCell (C : β → Finset α) (U : β → ℝ) (p : β → γ) (s : γ) (x : α) :=
  ∑ i ∈ univ.filter (fun i => p i = s), U i * ind (C i) x

omit [Fintype α] in
theorem groupExpand (C : β → Finset α) (U V : β → ℝ)
    (Bad : γ → γ → Matrix α α ℝ) (p : β → γ) :
    (∑ i, ∑ j, cellPart C U V Bad p i j) =
      prodM (fun x => ∑ i, if x ∈ C i then U i else 0)
        (fun y => ∑ j, if y ∈ C j then V j else 0)
        - ∑ s, ∑ t, mask (Bad s t) (prodM (groupCell C U p s) (groupCell C V p t)) := by
  ext x y
  let B (i j : β) := Bad (p i) (p j) x y * ((U i * ind (C i) x)*(V j*ind (C j) y))
  have eq : (∑ s, ∑ t, Bad s t x y * (groupCell C U p s x * groupCell C V p t y)) =
      ∑ i, ∑ j, B i j := by
    rw [← sum_fiberwise univ p (fun i => ∑ j, B i j)]
    apply sum_congr rfl
    intro s _
    unfold groupCell
    simp only [Finset.sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← sum_fiberwise univ p (B i)]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro j hj
    unfold B
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2]
  simp only [Matrix.sum_apply,cellPart,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mask,
    LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,prodM]
  rw [eq]
  simp only [Finset.sum_mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold B ind
  split <;> split <;> ring
theorem maskRankSum (Y T : Matrix α α ℝ)
    (a b : ι → γ → α → ℝ)
    (Bad : γ → γ → Matrix α α ℝ) (L : ℕ)
    (hb : ∀ s t, (mask Y (Bad s t)).rank ≤ L) :
    (mask Y (T - ∑ j, ∑ s, ∑ t, mask (Bad s t) (prodM (a j s) (b j t)))).rank
      ≤ (mask Y T).rank + Fintype.card ι * (Fintype.card γ * (Fintype.card γ * L)) := by
  simp only [map_sub,map_sum]
  simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply (rank_add _ _).trans
  refine Nat.add_le_add le_rfl ?_
  have each (j : ι) (s t : γ) :
      (-mask Y (mask (Bad s t) (prodM (a j s) (b j t)))).rank ≤ L := by
    rw [throughMask]
    have eq : -mask (mask Y (Bad s t)) (prodM (a j s) (b j t)) =
        mask (mask Y (Bad s t)) (prodM (-a j s) (b j t)) := by
      ext x y
      simp only [Matrix.neg_apply,mask,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
        prodM,Pi.neg_apply]
      ring
    rw [eq]
    exact (scaledRank _ _ _).trans (hb s t)
  have cols (j : ι) (s : γ) :
      (∑ t, -mask Y (mask (Bad s t) (prodM (a j s) (b j t)))).rank
          ≤ Fintype.card γ * L := by
    apply (rank_sum _ _).trans
    apply (sum_le_sum (fun t _ => each j s t)).trans
    simp
  have rows (j : ι) :
      (∑ s, ∑ t, -mask Y (mask (Bad s t) (prodM (a j s) (b j t)))).rank
          ≤ Fintype.card γ * (Fintype.card γ * L) := by
    apply (rank_sum _ _).trans
    apply (sum_le_sum (fun s _ => cols j s)).trans
    simp
  apply (rank_sum _ _).trans
  apply (sum_le_sum (fun j _ => rows j)).trans
  simp
omit [Fintype α] in
theorem remainderIdentity
    (C : β → Finset α) (Bad : γ → γ → Matrix α α ℝ) (p : β → γ)
    (f g w v : α → ℝ) (a b : ι → α → ℝ) (U V : ι → β → ℝ)
    (hu : ∀ j x, w x * a j x = ∑ i, if x ∈ C i then U j i else 0)
    (hv : ∀ j x, v x * b j x = ∑ i, if x ∈ C i then V j i else 0) :
    prodM (f * w) (g * v) + (∑ j, ∑ i, ∑ k, cellPart C (U j) (V j) Bad p i k) =
        mask (Matrix.of fun x y => f x * g y + ∑ j, a j x * b j y) (prodM w v) -
          ∑ j, ∑ s, ∑ t, mask (Bad s t)
            (prodM (groupCell C (U j) p s) (groupCell C (V j) p t)) := by
  simp only [groupExpand, sum_sub_distrib, ← hu, ← hv, ← add_sub_assoc]
  congr 1
  ext x y
  simp only [Matrix.add_apply,Matrix.sum_apply,mask,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.of_apply,prodM,Pi.mul_apply,add_mul,one_mul,sum_mul]
  simp only [mul_assoc, mul_comm, mul_left_comm]
/-- Strict-term obstruction for any cell extraction and grouped mask satisfying
the stated local estimates. The coefficients a,b have no height bound. -/
theorem strictCost [Nonempty α]
    (C : β → Finset α) (H : ℕ)
    (extract : ∀ s : Finset α, H ≤ s.card → ∃ i, (C i).Nonempty ∧ C i ⊆ s)
    (R Y : Matrix α α ℝ)
    (hR : Rᵀ*R = (Fintype.card α : ℝ) • (1 : Matrix α α ℝ))
    (q h : ℝ) (hq : 0 < q) (hh : 0 ≤ h) (hb : ∀ i j, |Y i j| ≤ h)
    (Bad : γ → γ → Matrix α α ℝ) (p : β → γ) (L : ℕ)
    (low : ∀ s t, (mask Y (Bad s t)).rank ≤ L)
    (localPos : ∀ i j, pays R Y q (prodM (ind (C i)) (ind (C j)) -
         mask (Bad (p i) (p j)) (prodM (ind (C i)) (ind (C j)))))
    (f g : α → ℝ)
    (dense : ∀ w ∈ boxW α (Fintype.card ι * H), ∀ v ∈ boxW α (Fintype.card ι * H),
      0 < score R Y (prodM (f * w) (g * v)) ∧ pays R Y q (prodM (f * w) (g * v)))
    (a b : ι → α → ℝ) (ha : ∀ j x, 0 ≤ a j x) (hb' : ∀ j x, 0 ≤ b j x) :
    let M := Matrix.of fun x y => f x * g y + ∑ j, a j x * b j y
    q^2 ≤ (((mask Y M).rank + Fintype.card ι *
       (Fintype.card γ * (Fintype.card γ * L)) : ℕ) : ℝ) * ((Fintype.card α : ℝ)^3 * h^2) := by
  intro M
  obtain ⟨w,hw,U,hU,hu⟩ := oneWeight a ha C H extract
  obtain ⟨v,hv,V,hV,hv'⟩ := oneWeight b hb' C H extract
  obtain ⟨first,hfirst⟩ := dense w hw v hv
  let T := ∑ j, ∑ i, ∑ k, cellPart C (U j) (V j) Bad p i k
  have hp : pays R Y q T := by
    refine pays_sum _ _ _ hq.le fun j => pays_sum _ _ _ hq.le fun i =>
      pays_sum _ _ _ hq.le fun k => ?_
    exact pays_smul R Y _ q _ (mul_nonneg (hU j i) (hV j k)) (localPos i k)
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  have st : 0 < score R Y (prodM (f * w) (g * v) + T) := by
    rw [map_add]
    exact add_pos_of_pos_of_nonneg first ((mul_nonneg hq.le (abs_nonneg _)).trans (hp x x))
  refine (rankObstruction R Y _ hR q h hq hh hb
    (pays_add R Y _ T hq.le hfirst hp) st).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have step : (mask Y (prodM (f * w) (g * v) + T)).rank ≤ (mask Y M).rank +
        Fintype.card ι * (Fintype.card γ * (Fintype.card γ * L)) := by
    unfold T
    rw [remainderIdentity C Bad p f g w v a b U V hu hv']
    refine (maskRankSum Y (mask M (prodM w v))
      (fun j => groupCell C (U j) p) (fun j => groupCell C (V j) p) Bad L low).trans ?_
    refine Nat.add_le_add ?_ le_rfl
    rw [throughMask]
    exact scaledRank w v _
  exact_mod_cast step
end
end StrictRank
