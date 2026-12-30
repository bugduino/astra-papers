import SliceMatrix
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}
variable (C : HalfCode R Q r) {P K L I : Finset R}

/-- Only the cuts produced by the trace recursion are needed. -/
theorem restricted_pins (a : P → Q) {t : ℕ} (ht : 1 ≤ t)
    (hK : 1 ≤ K.card) (room : K.card+P.card ≤ I.card)
    (hi : I.card+t=r) (hs : K.card+L.card+P.card+I.card=2*r)
    (ki : Disjoint K I) (li : Disjoint L I)
    (kp : Disjoint K P) (lp : Disjoint L P) (ip : Disjoint I P)
    {θ : ℝ} (pos : 0 ≤ θ)
    (N : R → ℝ) (hw : ∀ i ∈ I, 0 ≤ N i) (h : 1 ≤ ∏ i ∈ I, θ * N i)
    (u : R → Q → ℂ) (unit : ∀ i ∈ I, mass (u i) = 1)
    (cap : ∀ i ∈ I, ∀ b, ‖u i b‖^2 * N i ≤ 4)
    (f : (K → Q) → ℂ) (g : (L → Q) → ℂ) :
    (Fintype.card Q : ℝ) * (C.sliceTest a I K L u f g)^2 ≤
      4^P.card * θ^P.card * (Fintype.card Q : ℝ)^t * (mass f * mass g) := by
  obtain ⟨U,V,W,uv,uw,part,cu,cv,cw,heavy⟩ :=
    allocation I (fun i => θ * N i) (fun i hi => mul_nonneg pos (hw i hi)) h
      (I.card-P.card-K.card+1) (K.card-1)
  have su : U ⊆ I := by rw [← part]; exact subset_union_left.trans subset_union_left
  have sv : V ⊆ I := by rw [← part]; exact subset_union_right.trans subset_union_left
  have sw : W ⊆ I := by rw [← part]; exact subset_union_right
  have H := C.side_mass a (ki.mono_right su) (disjoint_union_left.mpr ⟨kp,ip.mono_left su⟩)
    u (fun i m => unit i (su m)) f
  have G := C.side_mass a (li.mono_right sv) (disjoint_union_left.mpr ⟨lp,ip.mono_left sv⟩)
    u (fun i m => unit i (sv m)) g
  let X := fun w : C.Pinned P a => ‖f (C.read K w.val)‖ * block u U w.val.val
  let Y := fun w : C.Pinned P a => ‖g (C.read L w.val)‖ * block u V w.val.val
  let Z := fun w : C.Pinned P a => block u W w.val.val
  have block_nn (S : Finset R) (w : R → Q) : 0 ≤ block u S w :=
    prod_nonneg fun _ _ => norm_nonneg _
  have bound := bounded_pair (x := X) (y := Y) (z := Z)
    (fun _ => mul_nonneg (norm_nonneg _) (block_nn _ _))
    (fun _ => mul_nonneg (norm_nonneg _) (block_nn _ _)) (fun _ => block_nn _ _)
    (fun w => spare u N W pos (fun i m => hw i (sw m)) heavy (fun i m => cap i (sw m))
      w.val.val) (by positivity) H G
  have eq : C.sliceTest a I K L u f g = ∑ w, Z w * (X w * Y w) := by
    apply sum_congr rfl
    intro w _
    unfold Z X Y
    rw [← part,block_multiply u uw,block_multiply u uv]
    ring
  rw [eq]
  apply (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (Fintype.card Q))).trans
  rw [show W.card = P.card by omega,
      show r-(K.card+U.card+P.card) = t-1 by omega,
      show r-(L.card+V.card+P.card) = 0 by omega, pow_zero]
  have eqpow : (Fintype.card Q : ℝ)^t =
      Fintype.card Q * (Fintype.card Q : ℝ)^(t-1) := by
    rw [← pow_succ',show t-1+1=t by omega]
  rw [eqpow]
  exact le_of_eq (by ring)

theorem restricted_operator [Nonempty Q] (a : P → Q) {t : ℕ} (ht : 1 ≤ t)
    (hK : 1 ≤ K.card) (room : K.card+P.card ≤ I.card)
    (hi : I.card+t=r) (hs : K.card+L.card+P.card+I.card=2*r)
    (ki : Disjoint K I) (li : Disjoint L I)
    (kp : Disjoint K P) (lp : Disjoint L P) (ip : Disjoint I P)
    {θ : ℝ} (pos : 0 ≤ θ)
    (N : R → ℝ) (hw : ∀ i ∈ I, 0 ≤ N i) (h : 1 ≤ ∏ i ∈ I, θ * N i)
    (u : R → Q → ℂ) (unit : ∀ i ∈ I, mass (u i) = 1)
    (cap : ∀ i ∈ I, ∀ b, ‖u i b‖^2 * N i ≤ 4)
    (z : C.Pinned P a → ℂ)
    (hz : ∀ w, ‖z w‖ = (Real.sqrt ((Fintype.card Q : ℝ)^t))⁻¹ * block u I w.val.val) :
    Mask.Operator (C.sliceMatrix a K L z) ((4*θ)^P.card * (1 / Fintype.card Q)) := by
  intro f g
  refine (pow_le_pow_left₀ (norm_nonneg _) (C.slice_magnitude a z u hz f g) 2).trans ?_
  have hq : (0:ℝ) < Fintype.card Q := by positivity
  have H := C.restricted_pins a ht hK room hi hs ki li kp lp ip pos N hw h u unit cap f g
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  apply (inv_mul_le_iff₀ (by positivity : 0 < (Fintype.card Q : ℝ)^t)).mpr
  apply le_of_mul_le_mul_left _ hq
  refine H.trans (le_of_eq ?_)
  rw [mul_pow (4:ℝ)]
  field_simp
  ring

end Candidate.HalfCode
