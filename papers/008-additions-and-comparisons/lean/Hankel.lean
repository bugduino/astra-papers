import EncodeTensor
import Mathlib.LinearAlgebra.Vandermonde
namespace Astra.Cert
noncomputable section
open Classical Finset Matrix
variable {X J K A B : Type} [Fintype J] [Fintype K] [Fintype A] [Fintype B] {g d : ℕ}

lemma single_kernel (a : A → J → ℤ) (b : K → A → ℤ) (c : A → B → ℤ)
    (H : (Fin d → B) → ℤ) (y : Fin d → K) (z : Fin d → J)
    (s : Fin d → B) (D : ℤ)
    (matchAt : ∀ i, contract a b c (y i) (z i) (s i) = D)
    (miss : ∀ i j, j ≠ s i → contract a b c (y i) (z i) j = 0) :
    kernel a b c H y z = D^d * H s := by
  unfold kernel
  rw [sum_eq_single s]
  · simp [matchAt]
  · intro j _ hj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    rw [prod_eq_zero (mem_univ i) (miss _ _ hi),zero_mul]
  · simp

def radix (g : ℕ) {b : ℕ} (a : Fin d → Fin b) := ∑ i, (a i).val * g^i.val

theorem digits_exist (hg : 0 < g) {x : ℕ} (h : x < g^d) :
    ∃ a : Fin d → Fin g, radix g a = x := by
  induction d generalizing x with
  | zero =>
    simp at h
    exact ⟨Fin.elim0,by simp [radix,h]⟩
  | succ d ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha⟩ := ih ((Nat.div_lt_iff_lt_mul hg).mpr h)
    refine ⟨Fin.cons (⟨x%g,Nat.mod_lt _ hg⟩ : Fin g) a,?_⟩
    rw [radix,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,
      pow_succ,← mul_assoc,← sum_mul]
    change x%g + radix g a * g = x
    rw [ha,mul_comm (x/g)]
    exact Nat.mod_add_div x g

def plusDigit (i j : Fin g) : Fin (2*g) := ⟨i.val+j.val,by omega⟩

lemma radix_plus (a b : Fin d → Fin g) :
    radix g (fun i => plusDigit (a i) (b i)) = radix g a + radix g b := by
  simp [radix,plusDigit,add_mul,sum_add_distrib]

def interpolation (g : ℕ) := (vandermonde (fun i : Fin (2*g) => (i.val : ℤ)))ᵀ
def multiplier (g : ℕ) := (interpolation g).det ^ 2
def inputV (g : ℕ) (i : Fin (2*g)) (j : Fin g) : ℤ := (i.val : ℤ)^j.val
def outputV (g : ℕ) (j : Fin g) (i : Fin (2*g)) := inputV g i j
def middleV (g : ℕ) (i j : Fin (2*g)) := (interpolation g).adjugate i j * (interpolation g).det

lemma multiplier_pos (g : ℕ) : 0 < multiplier g := by
  apply sq_pos_of_ne_zero
  rw [interpolation,det_transpose,det_vandermonde_ne_zero_iff]
  intro i j h
  change (i.val : ℤ) = j.val at h
  exact Fin.ext (by exact_mod_cast h)

lemma interpolation_contract (y z : Fin g) (j : Fin (2*g)) :
    contract (inputV g) (outputV g) (middleV g) y z j =
      if plusDigit y z = j then multiplier g else 0 := by
  let V := interpolation g
  calc
    _ = (V * V.adjugate) (plusDigit y z) j * V.det := by
      rw [Matrix.mul_apply,sum_mul]
      apply sum_congr rfl
      intro i _
      have he : V (plusDigit y z) i = inputV g i y * inputV g i z := by
        simp [V,interpolation,vandermonde_apply,plusDigit,inputV,pow_add]
      rw [he]
      unfold outputV middleV V
      ring
    _ = _ := by
      rw [mul_adjugate,Matrix.smul_apply,Matrix.one_apply]
      split <;> simp [multiplier,V,pow_two]

lemma hankel_kernel (H : ℕ → ℤ) (y z : Fin d → Fin g) :
    kernel (inputV g) (outputV g) (middleV g) (H ∘ radix g) y z =
      multiplier g ^ d * H (radix g y + radix g z) := by
  rw [← radix_plus]
  apply single_kernel _ _ _ _ _ _ (fun i => plusDigit (y i) (z i)) (multiplier g)
  · intro i
    rw [interpolation_contract,if_pos rfl]
  · intro i j h
    exact (interpolation_contract _ _ _).trans (if_neg (Ne.symm h))

theorem hankel_cost (w : ℕ) (hg : 0 < g) (H : ℕ → ℤ)
    (p : J → ℕ) (q : K → ℕ) (hi : Function.Injective p)
    (hp : ∀ j, p j < g^d) (hq : ∀ k, q k < g^d) (f : J → X → ℤ) :
    Proves (VectorOK w f)
      (VectorOK w (fun k x => ∑ j, (multiplier g ^ d * H (q k + p j)) * f j x))
      (w + tensorCost d (2*g) w) := by
  choose u hu using fun j => digits_exist hg (hp j)
  choose v hv using fun k => digits_exist hg (hq k)
  have hinj : Function.Injective u := by
    intro i j h
    apply hi
    rw [← hu,← hu,h]
  apply encoded_cost (inputV g) (outputV g) (middleV g) (H ∘ radix g) u v hinj
    (by simp; omega) (by simp) (by simp; omega) (by omega)
  intro k j
  rw [hankel_kernel,hv,hu]

#print axioms hankel_cost
end
end Astra.Cert
