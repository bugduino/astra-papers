import Codes
import Pins

/-! The operator bound of 537. The test vectors live on arbitrary entire
blocks. The sum takes absolute values before adding, so the estimate also
applies after an arbitrary change of phase at each word. -/
noncomputable section
namespace Candidate.HalfCode
open Finset
variable {R Q : Type} [Fintype R] [DecidableEq R] [Fintype Q] {r : ℕ}
variable (C : HalfCode R Q r) {K L I U V : Finset R}

def block (u : R → Q → ℂ) (I : Finset R) (w : R → Q) := ∏ i ∈ I, ‖u i (w i)‖

omit [Fintype R] [Fintype Q] in
theorem block_multiply (u : R → Q → ℂ) (d : Disjoint U V) (w : R → Q) :
    block u (U ∪ V) w = block u U w * block u V w := prod_union d

theorem block_mass (dis : Disjoint K U) (sz : K.card + U.card = r)
    (u : R → Q → ℂ) (f : (K → Q) → ℂ) :
    ∑ w : ↥C.words, (‖f (C.read K w)‖ * block u U w.val)^2 =
       mass f * ∏ i ∈ U, mass (u i) := by
  let e := Equiv.ofBijective _ (C.two_blocks dis sz)
  let v : U → Q → ℂ := fun i => u i.val
  let F := fun p : (K → Q) × (U → Q) => ‖f p.1‖^2 * ‖pure v p.2‖^2
  have E (w : ↥C.words) : (‖f (C.read K w)‖ * block u U w.val)^2 = F (e w) := by
    change _ = ‖f (C.read K w)‖^2 * ‖pure v (C.read U w)‖^2
    rw [mul_pow,pure,norm_prod,block,← prod_attach U]
    rfl
  simp_rw [E]
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  simp only [F,← mul_sum,← sum_mul]
  change mass f * mass (pure v) = _
  rw [pure_mass,← prod_attach U]
  rfl

def test (u : R → Q → ℂ) (I : Finset R) (K L : Finset R)
    (f : (K → Q) → ℂ) (g : (L → Q) → ℂ) :=
  ∑ w : ↥C.words, block u I w.val * ‖f (C.read K w)‖ * ‖g (C.read L w)‖

theorem middle_bound (dis : Disjoint K I) (dis' : Disjoint L I)
    (hk : K.card ≤ r) (hl : L.card ≤ r) (total : K.card + L.card + I.card = 2*r)
    (u : R → Q → ℂ) (f : (K → Q) → ℂ) (g : (L → Q) → ℂ) :
    C.test u I K L f g ^ 2 ≤ mass f * mass g * ∏ i ∈ I, mass (u i) := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show r - K.card ≤ I.card by omega)
  let V := I \ U
  have hv : V ⊆ I := sdiff_subset
  have vd : Disjoint U V := disjoint_sdiff_self_right
  have un : U ∪ V = I := union_sdiff_of_subset hu
  have hvc : U.card + V.card = I.card := (card_union_of_disjoint vd).symm.trans (congrArg _ un)
  have both : C.test u I K L f g =
      ∑ w : ↥C.words, (‖f (C.read K w)‖ * block u U w.val) *
        (‖g (C.read L w)‖ * block u V w.val) := by
    apply sum_congr rfl
    intro w _
    have E : block u I w.val = block u U w.val * block u V w.val := by rw [← block_multiply u vd,un]
    rw [E]
    ring
  rw [both]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  rw [C.block_mass (dis.mono_right hu) (by omega), C.block_mass (dis'.mono_right hv) (by omega)]
  have split : (∏ i ∈ I, mass (u i)) = (∏ i ∈ U, mass (u i)) * ∏ i ∈ V, mass (u i) := by
    rw [← prod_union vd,un]
  rw [split]
  ring

theorem small_bound (dis : Disjoint K I) (hl : r ≤ L.card)
    (total : K.card + L.card + I.card = 2*r) (u : R → Q → ℂ)
    (f : (K → Q) → ℂ) (g : (L → Q) → ℂ) :
    C.test u I K L f g ^ 2 ≤ (Fintype.card Q : ℝ)^(L.card-r) *
      (mass f * mass g * ∏ i ∈ I, mass (u i)) := by
  classical
  have ki := card_union_of_disjoint dis
  obtain ⟨T,ht,hc⟩ := C.extra_exists (K ∪ I) (by omega)
  obtain ⟨kt,it⟩ := disjoint_union_left.mp ht
  have d : Disjoint K (I ∪ T) := disjoint_union_right.mpr ⟨dis,kt⟩
  have itc := card_union_of_disjoint it
  let v : R → Q → ℂ := fun i b => if i ∈ I then u i b else 1
  have be (w : R → Q) : block v (I ∪ T) w = block u I w := by
    rw [block_multiply _ it]
    have h : block v T w = 1 := by
      exact prod_eq_one fun i hi => by simp [v,disjoint_right.mp it hi]
    rw [h,mul_one]
    exact prod_congr rfl fun i hi => by simp [v,hi]
  have me : ∏ i ∈ I ∪ T, mass (v i) =
      (∏ i ∈ I, mass (u i)) * (Fintype.card Q : ℝ)^(L.card-r) := by
    rw [prod_union it]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [v,hi]
    · rw [show L.card - r = T.card by omega,← prod_const]
      exact prod_congr rfl fun i hi => by simp [v,mass,disjoint_right.mp it hi]
  have ff := C.block_mass d (by omega) v f
  simp_rw [be,me] at ff
  have gg : (∑ w : ↥C.words, ‖g (C.read L w)‖^2) ≤ mass g := by
    let F := fun l => ‖g l‖^2
    change (∑ w : ↥C.words, F (C.read L w)) ≤ ∑ l, F l
    rw [← sum_image (C.determines hl).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have both : C.test u I K L f g =
      ∑ w : ↥C.words, (‖f (C.read K w)‖ * block u I w.val) * ‖g (C.read L w)‖ := by
    exact sum_congr rfl fun _ _ => by ring
  rw [both]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left gg (sum_nonneg fun _ _ => sq_nonneg _)).trans (le_of_eq ?_)
  rw [ff]
  ring

/-- 537 (3), unnormalized. Dividing by the contracted squared mass
q^t times the product of row energies gives the exponent -min(t,k,l). -/
theorem operator_bound (dis : Disjoint K I) (dis' : Disjoint L I)
    (total : K.card + L.card + I.card = 2*r) (u : R → Q → ℂ)
    (f : (K → Q) → ℂ) (g : (L → Q) → ℂ) :
    C.test u I K L f g ^ 2 ≤ (Fintype.card Q : ℝ)^((r-I.card) -
        min (r-I.card) (min K.card L.card)) *
      (mass f * mass g * ∏ i ∈ I, mass (u i)) := by
  by_cases hk : r ≤ K.card
  · have eq : C.test u I K L f g = C.test u I L K g f :=
      sum_congr rfl fun _ _ => by ring
    rw [eq,show (r-I.card) - min (r-I.card) (min K.card L.card) = K.card-r by omega,
      mul_comm (mass f)]
    exact C.small_bound dis' hk (by omega) u g f
  by_cases hl : r ≤ L.card
  · rw [show (r-I.card) - min (r-I.card) (min K.card L.card) = L.card-r by omega]
    exact C.small_bound dis hl total u f g
  rw [show (r-I.card) - min (r-I.card) (min K.card L.card) = 0 by omega,pow_zero,one_mul]
  exact C.middle_bound dis dis' (by omega) (by omega) total u f g

end Candidate.HalfCode
