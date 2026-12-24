import Blocks
noncomputable section
namespace Candidate.HalfCode
open Finset
open scoped Classical
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] {r : ℕ}
variable (C : HalfCode R Q r) {P K L I : Finset R}

def sliceTest (a : P → Q) (I K L : Finset R) (u : R → Q → ℂ)
    (f : (K → Q) → ℂ) (g : (L → Q) → ℂ) :=
  ∑ w : C.Pinned P a, block u I w.val.val * ‖f (C.read K w.val)‖ * ‖g (C.read L w.val)‖

/-- 538 (3) after clearing q and θ. The left sum is absolute even
before it is squared. Inserting a phase on each word is harmless. -/
theorem pinned_estimate [Nonempty Q] (a : P → Q) {t : ℕ} (ht : 1 ≤ t)
    (hK : 1 ≤ K.card) (hL : 1 ≤ L.card) (hp : P.card < r)
    (hi : I.card+t=r) (hs : K.card+L.card+P.card+I.card=2*r)
    (ki : Disjoint K I) (li : Disjoint L I)
    (kp : Disjoint K P) (lp : Disjoint L P) (ip : Disjoint I P)
    {θ : ℝ} (pos : 0 ≤ θ) (up : θ ≤ 1) (low : 1 ≤ θ * Fintype.card Q)
    (N : R → ℝ) (hw : ∀ i ∈ I, 0 ≤ N i) (h : 1 ≤ ∏ i ∈ I, θ * N i)
    (u : R → Q → ℂ) (unit : ∀ i ∈ I, mass (u i) = 1)
    (cap : ∀ i ∈ I, ∀ b, ‖u i b‖^2 * N i ≤ 4)
    (f : (K → Q) → ℂ) (g : (L → Q) → ℂ) :
    (Fintype.card Q : ℝ) * (C.sliceTest a I K L u f g)^2 ≤
      4^I.card * θ^P.card * (Fintype.card Q : ℝ)^t * (mass f * mass g) := by
  obtain ⟨U,V,W,uv,uw,part,cu,cv,cw,heavy⟩ :=
    allocation I (fun i => θ * N i) (fun i hi => mul_nonneg pos (hw i hi)) h
      (r-P.card-K.card) (r-P.card-L.card)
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
  obtain ⟨hd,hx⟩ := exponent_budget ht hK hL hp hi hs cu cv cw
  have q : (1:ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  have ex := exponents pos up q low (card_le_card sw) hd hx
  rw [pow_add] at ex
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ex (mul_nonneg (mass_nn f) (mass_nn g)))

end Candidate.HalfCode
