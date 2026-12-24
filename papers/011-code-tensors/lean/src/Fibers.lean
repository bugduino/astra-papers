import Arrays

/-! A coordinate chart on a half determines the codeword. A is the tuple of
omitted letters, T supplies the remaining letters for this half, and B
is the *entire* complementary tuple space including nonwords.
No linearity of the code is used. -/
noncomputable section
namespace Candidate
open Finset
open scoped ComplexConjugate

structure Cut (A T B : Type) where
  encode : (A × T) ↪ B

namespace Cut
variable {A T B : Type}
variable (C : Cut A T B)

/-- The two reconstruction properties used for a chosen cut, in coordinates. -/
def ofProjections {Ω : Type} (left : Ω → A) (extra : Ω → T) (right : Ω → B)
    (hl : Function.Bijective (fun w => (left w, extra w)))
    (hr : Function.Injective right) : Cut A T B :=
  ⟨(Equiv.ofBijective _ hl).symm.toEmbedding.trans ⟨right,hr⟩⟩

theorem ofProjections_eq {Ω : Type} (l : Ω → A) (t : Ω → T) (r : Ω → B)
    (hl : Function.Bijective (fun w => (l w, t w)))
    (hr : Function.Injective r) (w : Ω) :
    (ofProjections l t r hl hr).encode (l w,t w) = r w := by
  let e := Equiv.ofBijective _ hl
  change r (e.symm (e w)) = r w
  rw [e.symm_apply_apply]

def up (x : A → ℂ) : B → ℂ :=
  Function.extend C.encode (fun p => x p.1) (fun _ => 0)

@[simp] theorem up_on (x : A → ℂ) (a : A) (t : T) : C.up x (C.encode (a,t)) = x a :=
  C.encode.injective.extend_apply _ _ (a,t)

theorem up_off (x : A → ℂ) {b : B} (h : ¬ ∃ p, C.encode p = b) : C.up x b = 0 := by
  simp [up, Function.extend, h]

variable [Fintype T]

def down (y : B → ℂ) (a : A) : ℂ := ∑ t, y (C.encode (a,t))

/-- The Gram matrix identity B*B = |T| Id. -/
@[simp] theorem gram (x : A → ℂ) (a : A) :
    C.down (C.up x) a = (Fintype.card T : ℂ) * x a := by
  simp [down]

def compress (y : B → ℂ) (a : A) : ℂ := C.down y a / (Fintype.card T : ℂ)
def project (y : B → ℂ) := C.up (C.compress y)

variable [Nonempty T]

@[simp] theorem compress_up (x : A → ℂ) : C.compress (C.up x) = x := by
  ext1 a
  unfold compress
  rw [gram, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := T))]

@[simp] theorem project_project (y : B → ℂ) : C.project (C.project y) = C.project y := by
  simp [project]

variable [Fintype A] [Fintype B]
omit [Nonempty T] in
theorem support_sum {M : Type*} [AddCommMonoid M] (f : B → M)
    (h : ∀ b, (¬ ∃ p, C.encode p = b) → f b = 0) :
    ∑ b, f b = ∑ a, ∑ t, f (C.encode (a,t)) := by
  classical
  calc
    _ = ∑ b ∈ univ.image C.encode, f b := by
      symm
      apply sum_subset (subset_univ _)
      intro b _ hb
      exact h b (by simpa using hb)
    _ = _ := by
      rw [sum_image (fun _ _ _ _ h' => C.encode.injective h'), Fintype.sum_prod_type]

omit [Nonempty T] in
theorem adjoint (x : A → ℂ) (y : B → ℂ) :
    cross (C.up x) y = cross x (C.down y) := by
  unfold cross
  rw [C.support_sum (fun b => conj (C.up x b) * y b)
    (by intro b h; simp [C.up_off x h])]
  simp [down, mul_sum]

omit [Nonempty T] in
theorem up_mass (x : A → ℂ) : mass (C.up x) = Fintype.card T * mass x := by
  unfold mass
  rw [C.support_sum (fun b => ‖C.up x b‖ ^ 2)
    (by intro b h; simp [C.up_off x h])]
  simp [mul_sum]

omit [Nonempty T] in
theorem up_cross (x y : A → ℂ) :
    cross (C.up x) (C.up y) = Fintype.card T * cross x y := by
  rw [adjoint]
  simp [cross, mul_sum, mul_left_comm]

omit [Nonempty T] in
theorem up_overlap (x y : A → ℂ) :
    overlap (C.up x) (C.up y) = Fintype.card T * overlap x y := by
  unfold overlap
  rw [C.support_sum (fun b => ‖C.up x b‖ * ‖C.up y b‖)
    (by intro b h; simp [C.up_off x h])]
  simp [mul_sum]

/-- Pull a squared cosine bound back through the isometry on its range.
The scaling cancels exactly, including for a zero projected response. -/
theorem pullback {x y : A → ℂ} {ε : ℝ}
    (h : ‖cross (C.up x) (C.up y)‖^2 ≤ ε * mass (C.up x) * mass (C.up y)) :
    ‖cross x y‖^2 ≤ ε * mass x * mass y := by
  rw [up_cross, norm_mul, Complex.norm_natCast, mul_pow, up_mass, up_mass] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card T : ℝ)^2 by positivity)
  exact h.trans (le_of_eq (by ring))

theorem pullback_abs {x y : A → ℂ} {ε : ℝ}
    (h : overlap (C.up x) (C.up y) ^ 2 ≤ ε * mass (C.up x) * mass (C.up y)) :
    overlap x y ^ 2 ≤ ε * mass x * mass y := by
  rw [up_overlap, mul_pow, up_mass, up_mass] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card T : ℝ)^2 by positivity)
  exact h.trans (le_of_eq (by ring))

theorem orthogonal_error (x : A → ℂ) (y : B → ℂ) :
    cross (C.up x) (y - C.project y) = 0 := by
  rw [adjoint]
  have zero : C.down (y - C.project y) = 0 := by
    funext a
    change (∑ t, (y (C.encode (a,t)) - C.up (C.compress y) (C.encode (a,t)))) = 0
    rw [sum_sub_distrib]
    change C.down y a - C.down (C.up (C.compress y)) a = 0
    rw [gram, compress, mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := T)), sub_self]
  simp [zero, cross]

end Cut
end Candidate
