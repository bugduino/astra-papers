import Character021
import Groups021
import Scales021

/-!
# Cube instances

Both directions of each cube edge receive their own block. Each vertex sees
2k blocks, with no change in parity, and a cut counts both orientations.
-/
namespace Cube021
noncomputable section
open Finset StrictRank
open scoped Classical

abbrev Vertex (k : ℕ) := Fin k → Bit
abbrev Edge (k : ℕ) := Fin k × Vertex k

variable {k : ℕ}

def step (i : Fin k) : Vertex k := fun j => if i = j then 1 else 0

def test (v : Vertex k) (e : Edge k) : Bit :=
  (if v = e.2 then 1 else 0) + (if v = e.2 + step e.1 then 1 else 0)

def twist {B : Type} (v : Vertex k) (_ : Word (Edge k) B) : Bit :=
  if v = 0 then 1 else 0

@[simp] theorem vertex_card (k : ℕ) : Fintype.card (Vertex k) = 2 ^ k := by
  simp [Vertex,Bit,Fintype.card_fun,ZMod.card]

@[simp] theorem edge_card (k : ℕ) : Fintype.card (Edge k) = k * 2 ^ k := by
  rw [Fintype.card_prod, Fintype.card_fin, vertex_card]

private def mismatch (T : Finset (Vertex k)) (x y : Vertex k) : ℕ :=
  if x ∈ T ↔ y ∈ T then 0 else 1

private def diff (T : Finset (Vertex k)) (a : Vertex k) : ℕ :=
  ∑ x, mismatch T x (x + a)

private lemma edge_eq (T : Finset (Vertex k)) :
    (edge test T).card = ∑ i, diff T (step i) := by
  rw [edge, card_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  simp only [test,sum_add_distrib,sum_ite_eq',mismatch]
  by_cases hx : x ∈ T <;> by_cases hy : x + step i ∈ T <;>
    simp [hx,hy, show (1 : Bit) + 1 = 0 by decide]

/-- Every vertex has two incident directed edges per coordinate. -/
theorem degree (v : Vertex k) : (edge test {v}).card = 2 * k := by
  rw [edge_eq]
  have two (i : Fin k) : diff {v} (step i) = 2 := by
    have split (x : Vertex k) : mismatch {v} x (x + step i) =
        (if x = v then 1 else 0) + (if x + step i = v then 1 else 0) := by
      have hn : x + step i ≠ x := by
        intro h
        have hi : x i + 1 = x i := by simpa [step] using congrFun h i
        exact one_ne_zero (add_left_cancel (hi.trans (add_zero _).symm))
      by_cases h : x = v
      · subst v
        simp [mismatch,hn]
      · by_cases h' : x + step i = v <;> simp [mismatch,h,h']
    have hh : (∑ x : Vertex k, if x + step i = v then 1 else 0 : ℕ) =
        ∑ x : Vertex k, if x = v then 1 else 0 :=
      Equiv.sum_comp (Equiv.addRight (step i)) (fun x => if x = v then 1 else 0)
    simp only [diff,split,sum_add_distrib,hh]
    simp
  simp [two,Nat.mul_comm]

@[simp] private lemma diff_zero (T : Finset (Vertex k)) : diff T 0 = 0 := by
  simp [diff,mismatch]

private lemma triangle (T : Finset (Vertex k)) (a b : Vertex k) :
    diff T (a+b) ≤ diff T a + diff T b := by
  have hh : (∑ x, mismatch T (x+a) (x+a+b)) = diff T b :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => mismatch T x (x+b))
  rw [← hh, diff, diff, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← add_assoc]
  by_cases hx : x ∈ T <;> by_cases ha : x+a ∈ T <;> by_cases hb : x+a+b ∈ T <;>
    simp [mismatch,hx,ha,hb]

private lemma changes (T : Finset (Vertex k)) (a : Vertex k) :
    diff T a ≤ ∑ i, if a i = 1 then diff T (step i) else 0 := by
  let f i := if a i = 1 then step i else (0 : Vertex k)
  have he : ∑ i, f i = a := by
    funext j
    rw [sum_apply, sum_eq_single j]
    · rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (a j) with h|h <;> simp [f,h,step]
    · intro i _ h
      by_cases hi : a i = 1 <;> simp [f, hi, step,h]
    · simp
  have ht (s : Finset (Fin k)) : diff T (∑ i ∈ s, f i) ≤ ∑ i ∈ s, diff T (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (triangle _ _ _).trans (Nat.add_le_add_left ih _)
  have h := ht univ
  rw [he] at h
  refine h.trans (le_of_eq ?_)
  apply sum_congr rfl
  intro i _
  by_cases hi : a i = 1 <;> simp [f, hi]


private lemma average (T : Finset (Vertex k)) :
    ∑ a, diff T a = 2 * T.card * (2^k - T.card) := by
  have ht (x : Vertex k) :
      ∑ a, mismatch T x (x+a) = ∑ y, mismatch T x y :=
    Equiv.sum_comp (Equiv.addLeft x) (mismatch T x)
  have yes (x : Vertex k) (hx : x ∈ T) : ∑ y, mismatch T x y = Tᶜ.card := by
    have H (y) : mismatch T x y = if y ∈ Tᶜ then 1 else 0 := by
      by_cases hy : y ∈ T <;> simp [mismatch,hx,hy]
    simp only [H, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one]
  have no (x : Vertex k) (hx : x ∈ Tᶜ) : ∑ y, mismatch T x y = T.card := by
    have H (y) : mismatch T x y = if y ∈ T then 1 else 0 := by
      by_cases hy : y ∈ T <;> simp [mismatch,mem_compl.mp hx,hy]
    simp [H]
  unfold diff
  rw [sum_comm]
  simp only [ht]
  rw [← sum_add_sum_compl T,sum_congr rfl yes,sum_congr rfl no]
  simp only [sum_const, smul_eq_mul, card_compl, vertex_card]
  ring

private lemma half (i : Fin k) (z : ℕ) :
    2 * (∑ a : Vertex k, if a i = 1 then z else 0) = 2^k * z := by
  let f (a : Vertex k) := if a i = 1 then z else 0
  have he : ∑ a, f (a+step i) = ∑ a, f a := Equiv.sum_comp (Equiv.addRight (step i)) f
  change 2 * ∑ a, f a = _
  rw [two_mul, ← he]
  conv_lhs => rhs; rw [he]
  rw [← sum_add_distrib]
  have h (a : Vertex k) : f (a + step i) + f a = z := by
    rcases (show ∀ x : Bit, x = 0 ∨ x = 1 by decide) (a i) with h|h <;>
      simp [f,step,h,show (1 : Bit) + 1 = 0 by decide]
  simp [h]

/-- Each translation breaks up into coordinate flips, and each flip is
used by exactly half the translations. -/
theorem crossing_bound (T : Finset (Vertex k)) :
    2 * (2 * T.card * (2^k - T.card)) ≤ 2^k * (edge test T).card := by
  rw [← average,edge_eq]
  refine (Nat.mul_le_mul_left 2 (sum_le_sum (fun a _ => changes T a))).trans ?_
  rw [sum_comm,mul_sum, mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => half i _)

theorem expansion (T : Finset (Vertex k)) (ht : 2 * T.card ≤ 2^k) :
    2 * T.card ≤ (edge test T).card := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by positivity)
  calc
    _ ≤ (2*(2^k - T.card)) * (2*T.card) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
    _ ≤ _ := crossing_bound T

theorem boundary_ne (T : Finset (Vertex k)) (hne : T.Nonempty)
    (ht : T.card ≤ 2^k/4) : (edge test T).Nonempty := by
  have H := expansion T (by omega)
  have hp := card_pos.mpr hne
  exact card_pos.mp (by omega)

theorem window (k : ℕ) :
    Groups021.Window (edge (test (k := k))) (2^k/4) (2^k/1024)
      (2*(2^k/1024)) (128*(2^k/1024)) := by
  intro T ht
  have H := expansion T (by omega)
  omega

variable {B : Type} [Fintype B]

/-- Each directed edge contributes at both endpoints. Only the charge at
the zero vertex remains in the total parity. -/
theorem parity (x y : Word (Edge k) B) :
    ∑ i, check test twist i x y = 1 := by
  have hz (e : Edge k) : ∑ i, test i e = 0 := by
    simp [test,sum_add_distrib,show (1 : Bit) + 1 = 0 by decide]
  unfold check
  rw [sum_add_distrib, sum_comm (f := fun i e => test i e * dotB (x e) (y e))]
  simp [twist,← sum_mul,hz]

theorem positive (x y : Word (Edge k) B) :
    0 < violations (chars test twist) univ x y := by
  have H : ∃ i, check test twist i x y ≠ 0 := by
    by_contra! h
    have hh := parity x y
    simp [h] at hh
  obtain ⟨i,hi⟩ := H
  simp only [violations, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, deficit, chars,
    Matrix.of_apply, sum_singleton]
  apply mul_pos (by norm_num)
  apply sum_pos'
  · intro j _
    unfold signBit
    split <;> norm_num
  · exact ⟨i,mem_univ _,by simp [signBit,hi]⟩


/-- The arithmetic is separated from the combinatorial proof so that the
integer divisions in the public instance disappear before comparing powers. -/
private theorem numeric {m b d l c : ℕ} (hk : 64 ≤ k) (hm : m = 2^k) (hb : b = k*m)
    (hd : m = 1024*d) (hl : l = 2^(8*k*d)) (hc : c ≤ 2^m) :
    Scales021.Size b b m c d l := by
  have huge : 65536 ≤ m := by
    rw [hm]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ k)
  have hd0 : 64 ≤ d := by omega
  have kk : k ≤ m := hm.symm ▸ (Nat.lt_two_pow_self (n := k)).le
  have hmb : m ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (by omega)
  have b0 : b = 128 * (8*k*d) := by rw [hb,hd]; ring
  have l0 : 2 ≤ l := by
    rw [hl]
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (by have := Nat.mul_le_mul_right d (show 1 ≤ 8*k by omega); omega : 1 ≤ 8*k*d)
  have terms : 2^m ≤ l^2 := by
    rw [hl, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h := Nat.mul_le_mul_right d (show 512 ≤ 8*k by omega)
    omega
  refine ⟨l0, by omega, by omega, ?_, ?_, ?_, hc.trans terms, ?_⟩
  · rw [hl, ← pow_mul, Nat.mul_comm (8*k*d) 128, b0]
  · rw [hl, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [b0, Nat.mul_comm 128]
    exact Nat.mul_le_mul_left _ (by omega)
  · exact (Nat.lt_two_pow_self (n := m)).le.trans terms
  · have hbb : b ≤ m^2 := by rw [hb, pow_two]; exact Nat.mul_le_mul_right m kk
    have H : 1 + b*b ≤ 2^(5*k) := by
      have hp : 1 ≤ m^4 := Nat.one_le_pow _ _ (by omega)
      have hh : b*b ≤ m^4 := by
        simpa only [← pow_add] using Nat.mul_le_mul hbb hbb
      calc
        _ ≤ 2 * m^4 := by omega
        _ ≤ m * m^4 := Nat.mul_le_mul_right _ (by omega)
        _ = 2^(5*k) := by rw [hm, Nat.mul_comm 5 k, pow_mul]; ring
    calc
      _ ≤ 2 * (2^(5*k))^(4*d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H _)
      _ = 2^((5*k)*(4*d)+1) := by rw [pow_succ, pow_mul 2 (5*k) (4*d), mul_comm]
      _ ≤ l^16 := by
        rw [hl, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        have hkd : 0 < k*d := Nat.mul_pos (by omega) (by omega)
        rw [show 5*k*(4*d) = 20*(k*d) by ring, show 8*k*d*16 = 128*(k*d) by ring]
        omega

/-- All scales for the doubled cube. The block count is k·2^k, which is
also the chosen number of bits in each block. -/
theorem size (k : ℕ) (hk : 64 ≤ k) :
    Scales021.Size (Fintype.card (Edge k)) (k*2^k) (Fintype.card (Vertex k))
      (Groups021.ball (Vertex k) (2^k/4)).card (2^k/1024) (2^(k*2^k/128)) := by
  have hd : 2^k = 1024 * (2^k / 1024) :=
    (Nat.mul_div_cancel' (pow_dvd_pow 2 (by omega : 10 ≤ k))).symm
  have hl : k*2^k/128 = 8*k*(2^k/1024) := by
    conv_lhs => rw [hd]
    rw [show k * (1024*(2^k/1024)) = 128*(8*k*(2^k/1024)) by ring]
    exact Nat.mul_div_cancel_left _ (by decide)
  rw [edge_card,vertex_card,hl]
  apply numeric hk rfl rfl hd rfl
  exact (card_le_univ _).trans (by rw [Fintype.card_finset, vertex_card])

/-- Count a bit for each vertex and each assignment to its incident labels. -/
theorem input_bound (k : ℕ) :
    2^k * (2^(k*2^k))^(2*k) ≤ (2:ℕ)^(3*k^2*2^k) := by
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  by_cases hk : k = 0
  · simp [hk]
  have sub : k ≤ k^2*2^k := by
    rw [pow_two]
    exact (Nat.le_mul_of_pos_right k (by omega : 0 < k)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  rw [show k*2^k*(2*k) = 2*(k^2*2^k) by ring,
    show 3*k^2*2^k = 3*(k^2*2^k) by ring]
  omega

/-- Supply a separate Boolean input for every tuple of incident labels. -/
abbrev Input (k : ℕ) (B : Type) :=
  Σ i : Vertex k, Word ↥(edge test {i}) B

theorem input_card (k : ℕ) (B : Type) [Fintype B] :
    Fintype.card (Input k B) = 2^k * (2^Fintype.card B)^(2*k) := by
  rw [Fintype.card_sigma]
  simp only [Word, Fintype.card_fun, Fintype.card_coe, degree, Bit, ZMod.card]
  simp [Vertex, Bit, Fintype.card_fun, ZMod.card]

theorem ordinary (k : ℕ) (B : Type) [Fintype B] :
    ∃ (a b : Input k B → Word (Edge k) B → ℝ),
      (∀ j x, 0 ≤ a j x) ∧ (∀ j y, 0 ≤ b j y) ∧
        ∀ x y, violations (chars test twist) univ x y = ∑ j, a j x * b j y := by
  let a := fun (j : Input k B) (x : Word (Edge k) B) =>
    if j.2 = subword (edge test {j.1}) x then (1:ℝ) else 0
  let b := fun (j : Input k B) (y : Word (Edge k) B) =>
    if twist j.1 y + dotW j.2 (subword (edge test {j.1}) y) = 0 then (0:ℝ) else 1
  refine ⟨a,b,?_,?_,?_⟩
  · intro j x
    unfold a
    split <;> simp
  · intro j y
    unfold b
    split <;> simp
  · intro x y
    simp only [violations, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, deficit, Matrix.of_apply,
      mul_sum, Fintype.sum_sigma, a, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
    apply sum_congr rfl
    intro i _
    rw [chars_expand, sum_singleton, ← sign_mul]
    simp only [b,subword_dot, signBit]
    split <;> norm_num

end
end Cube021
