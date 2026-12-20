import Leaves
import FiniteBounds

namespace Astra.Finite
noncomputable section
open Classical Finset Real
variable {J : Type} [Fintype J]

abbrev Line (J : Type) := V (Option J)
abbrev Family (J : Type) := V J → Line J
def value (a : Line J) (p : V J) := a none + ∑ j, a (some j)*p j

@[simp] lemma value_zero (p : V J) : value 0 p = 0 := by simp [value]
@[simp] lemma value_add (a b : Line J) (p : V J) :
    value (a+b) p = value a p + value b p := by
  simp [value,add_mul,sum_add_distrib]; ring
@[simp] lemma value_sub (a b : Line J) (p : V J) :
    value (a-b) p = value a p - value b p := by
  simp [value,sub_mul,sum_sub_distrib]; ring

/-- Both the realized function and each selected affine extension have
the same explicit sensitivity estimate. -/
def Regular (n : ℕ) (u : Family J) :=
  (∀ p j, ∃ z : ℤ, u p (some j) = z) ∧
  ∀ (p q : V J) (s : ℝ), 0 ≤ s → (∀ i, |p i-q i| ≤ s) →
    |value (u p) p - value (u q) q| ≤ 2^n*s ∧
    ∀ x, |value (u x) p - value (u x) q| ≤ 2^n*s

variable {n m : ℕ} {a b : Family J}

lemma Regular.up (h : Regular n a) (le : n ≤ m) : Regular m a := by
  refine ⟨h.1,fun p q s hs hd => ?_⟩
  have t := h.2 p q s hs hd
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le) hs
  exact ⟨t.1.trans e,fun x => (t.2 x).trans e⟩

lemma Regular.plus (ha : Regular n a) (hb : Regular n b) : Regular (n+1) (a+b) := by
  constructor
  · intro p j
    obtain ⟨z,hz⟩ := ha.1 p j
    obtain ⟨w,hw⟩ := hb.1 p j
    exact ⟨z+w,by simp [hz,hw]⟩
  intro p q s hs hd
  have u := ha.2 p q s hs hd
  have v := hb.2 p q s hs hd
  have bound (x y z w : ℝ) (e : |x-y| ≤ 2^n*s) (f : |z-w| ≤ 2^n*s) :
      |x+z-(y+w)| ≤ 2^(n+1)*s := by
    rw [add_sub_add_comm,pow_succ]
    exact (abs_add_le _ _).trans (by linarith)
  simp only [Pi.add_apply,value_add]
  exact ⟨bound _ _ _ _ u.1 v.1,fun x => bound _ _ _ _ (u.2 x) (v.2 x)⟩

lemma Regular.minus (ha : Regular n a) (hb : Regular n b) : Regular (n+1) (a-b) := by
  constructor
  · intro p j
    obtain ⟨z,hz⟩ := ha.1 p j
    obtain ⟨w,hw⟩ := hb.1 p j
    exact ⟨z-w,by simp [hz,hw]⟩
  intro p q s hs hd
  have u := ha.2 p q s hs hd
  have v := hb.2 p q s hs hd
  have bound (x y z w : ℝ) (e : |x-y| ≤ 2^n*s) (f : |z-w| ≤ 2^n*s) :
      |x-z-(y-w)| ≤ 2^(n+1)*s := by
    rw [sub_sub_sub_comm,pow_succ]
    exact (abs_sub _ _).trans (by linarith)
  simp only [Pi.sub_apply,value_sub]
  exact ⟨bound _ _ _ _ u.1 v.1,fun x => bound _ _ _ _ (u.2 x) (v.2 x)⟩

def chooseL (a b : Family J) : Family J := fun p =>
  if value (a p) p ≤ value (b p) p then b p else a p

@[simp] lemma choose_value (a b : Family J) (p : V J) :
    value (chooseL a b p) p = max (value (a p) p) (value (b p) p) := by
  unfold chooseL
  split
  · exact (max_eq_right ‹_›).symm
  · exact (max_eq_left (le_of_not_ge ‹_›)).symm

lemma maximum_bound {x y u v s : ℝ} (h : |x-y| ≤ s) (k : |u-v| ≤ s) :
    |max x u - max y v| ≤ s := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨k1,k2⟩ := abs_le.mp k
  rw [abs_le]
  constructor
  · rcases max_choice y v with e|e <;> linarith [le_max_left x u,le_max_right x u]
  · rcases max_choice x u with e|e <;> linarith [le_max_left y v,le_max_right y v]

lemma Regular.higher (ha : Regular n a) (hb : Regular n b) : Regular n (chooseL a b) := by
  refine ⟨fun p j => ?_,fun p q s hs hd => ?_⟩
  · unfold chooseL
    split
    · exact hb.1 p j
    · exact ha.1 p j
  have u := ha.2 p q s hs hd
  have v := hb.2 p q s hs hd
  rw [choose_value,choose_value]
  refine ⟨maximum_bound u.1 v.1,fun x => ?_⟩
  unfold chooseL
  split
  · exact v.2 x
  · exact u.2 x

def maxGate (a b : Family J) : Gate (Option J) (V J) where
  u := b-a
  z := chooseL a b - a
  branch p := by
    simp only [Pi.sub_apply,chooseL]
    split <;> simp

lemma Regular.maxGate_ok (ha : Regular n a) (hb : Regular n b) :
    Regular (n+1) (maxGate a b).z := (ha.higher hb).minus ha

end
end Astra.Finite
