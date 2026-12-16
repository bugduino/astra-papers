import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Binary Toeplitz compression for the perfect hash lemma in §5.
An input of a+1 bits and output of b bits require a+b seed bits.
All comparisons concern the actual product over the field of two elements.
-/
namespace Hazard.Hash
noncomputable section
open Classical Finset

abbrev Bits (n : ℕ) := Fin n → ZMod 2
variable {a b : ℕ}

theorem bit_count (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  rw [Fintype.card_fun, Fintype.card_fin,ZMod.card]

def diagonal (i : Fin b) (j : Fin (a+1)) : Fin (a+b) :=
  ⟨i.val + (a - j.val), by omega⟩

def toeplitz (s : Bits (a+b)) (x : Bits (a+1)) : Bits b :=
  fun i => ∑ j, s (diagonal i j) * x j

def pivots (b : ℕ) (j : Fin (a+1)) : Finset (Fin (a+b)) :=
  univ.image (fun i : Fin b => diagonal i j)

theorem pivot_count (b : ℕ) (j : Fin (a+1)) : (pivots b j).card = b := by
  have inj : Function.Injective (fun i : Fin b => diagonal i j) := by
    intro i k he
    have := congrArg Fin.val he
    simp only [diagonal] at this
    omega
  rw [pivots,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

private theorem binary_cancel : ∀ s t x y : ZMod 2,
    x ≠ y → s * (x-y) - t * (x-y) = 0 → s = t := by decide

/-- Only one diagonal per output row is needed to distinguish the seeds.
Pick the first column where x and y disagree and the first diagonal
where the seeds disagree. All other terms in that row cancel. -/
theorem seed_recovery (s t : Bits (a+b)) (x y : Bits (a+1))
    (j : Fin (a+1)) (diff : x j ≠ y j)
    (earliest : ∀ k, x k ≠ y k → j ≤ k)
    (outside : ∀ d ∉ pivots b j, s d = t d)
    (h : toeplitz (b := b) s x - toeplitz s y =
      toeplitz (b := b) t x - toeplitz t y) : s = t := by
  by_contra he
  let D := univ.filter (fun i => s i ≠ t i)
  have ex : D.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨d,hd,first⟩ := exists_min_image D Fin.val ex
  have sd := (mem_filter.mp hd).2
  have mem : d ∈ pivots b j := by
    by_contra h'
    exact sd (outside _ h')
  obtain ⟨i,_,rfl⟩ := mem_image.mp mem
  apply sd
  apply binary_cancel _ _ _ _ diff
  let f (k : Fin (a+1)) := s (diagonal i k) * (x k-y k) - t (diagonal i k) * (x k-y k)
  have eq : ∑ k, f k = 0 := by
    simp only [f, mul_sub, sum_sub_distrib]
    change toeplitz s x i - toeplitz s y i - (toeplitz t x i - toeplitz t y i) = 0
    exact sub_eq_zero.mpr (congrFun h i)
  rw [sum_eq_single j] at eq
  · exact eq
  · intro k _ hkj
    by_cases hxy : x k = y k
    · simp [f,hxy]
    have stop : s (diagonal i k) = t (diagonal i k) := by
      by_contra z
      have hh := first _ (mem_filter.mpr ⟨mem_univ _,z⟩)
      simp only [diagonal] at hh
      have le := earliest k hxy
      omega
    simp [f,stop]
  · simp

abbrev Free (b : ℕ) (j : Fin (a+1)) := {i : Fin (a+b) // i ∉ pivots b j}

theorem free_count (b : ℕ) (j : Fin (a+1)) : Fintype.card (Free b j) = a := by
  rw [Fintype.card_subtype_compl (fun i => i ∈ pivots b j),Fintype.card_coe,
    pivot_count,Fintype.card_fin]
  omega

def project (j : Fin (a+1)) (x y : Bits (a+1)) (s : Bits (a+b)) :
    (Free b j → ZMod 2) × Bits b :=
  (fun i => s i.val, toeplitz s x - toeplitz s y)

theorem projection_bijective (x y : Bits (a+1))
    (j : Fin (a+1)) (diff : x j ≠ y j)
    (earliest : ∀ k, x k ≠ y k → j ≤ k) :
    Function.Bijective (project (b := b) j x y) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro s t e
    exact seed_recovery s t x y j diff earliest
      (fun i hi => congrFun (congrArg Prod.fst e) ⟨i,hi⟩) (congrArg Prod.snd e)
  · rw [bit_count,Fintype.card_prod,bit_count,Fintype.card_fun,ZMod.card,free_count,pow_add]

/-- Every difference string occurs exactly 2^a times. No independence
assumption is needed about the different pairs of input words. -/
theorem uniform_difference (x y : Bits (a+1)) (ne : x ≠ y) (z : Bits b) :
    Fintype.card {s : Bits (a+b) // toeplitz s x - toeplitz s y = z} = 2^a := by
  let S := univ.filter (fun k => x k ≠ y k)
  have ex : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image S id ex
  have bi := projection_bijective (b := b) x y j (mem_filter.mp hj).2
    (fun k e => hmin k (mem_filter.mpr ⟨mem_univ _,e⟩))
  let p : {s : Bits (a+b) // toeplitz s x - toeplitz s y = z} → (Free b j → ZMod 2) :=
    fun s i => s.val i.val
  have bp : Function.Bijective p := by
    constructor
    · intro s t eq
      exact Subtype.ext (bi.1 (Prod.ext eq (s.2.trans t.2.symm)))
    · intro f
      obtain ⟨s,e⟩ := bi.2 (f,z)
      exact ⟨⟨s,congrArg Prod.snd e⟩,congrArg Prod.fst e⟩
  rw [Fintype.card_congr (Equiv.ofBijective p bp),Fintype.card_fun,ZMod.card,free_count]

def collision (b : ℕ) (p : Bits (a+1) × Bits (a+1)) : Finset (Bits (a+b)) :=
  univ.filter fun s => p.1 ≠ p.2 ∧ toeplitz (b := b) s p.1 = toeplitz s p.2

theorem collision_count (b : ℕ) (p : Bits (a+1) × Bits (a+1)) :
    (collision b p).card ≤ 2^a := by
  by_cases h : p.1 = p.2
  · simp [collision,h]
  · have c := uniform_difference p.1 p.2 h (0 : Bits b)
    rw [Fintype.card_subtype] at c
    simpa [collision,sub_eq_zero,h] using c.le

theorem compress (w b : ℕ) (room : w^2 < 2^b)
    (S : Finset (Bits (a+1))) (h : S.card ≤ w) :
    ∃ seed : Bits (a+b), Set.InjOn (toeplitz (b := b) seed) (S : Set _) := by
  let bad := (S ×ˢ S).biUnion (collision b)
  have size : bad.card < Fintype.card (Bits (a+b)) := by
    calc
      bad.card ≤ ∑ _p ∈ S ×ˢ S, 2^a :=
        card_biUnion_le.trans (sum_le_sum fun p _ => collision_count b p)
      _ = S.card * S.card * 2^a := by rw [sum_const,card_product]; rfl
      _ ≤ w^2 * 2^a := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
      _ < 2^b * 2^a := Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos (by decide))
      _ = Fintype.card (Bits (a+b)) := by rw [bit_count,pow_add,mul_comm]
  have good : ∃ seed, seed ∉ bad := by
    by_contra! hbad
    have sub : univ ⊆ bad := fun i _ => hbad i
    exact (Nat.not_le.mpr size) (by simpa only [card_univ] using card_le_card sub)
  obtain ⟨s,hs⟩ := good
  refine ⟨s,?_⟩
  intro x hx y hy he
  apply Classical.byContradiction
  intro hne
  exact hs (mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,
    mem_filter.mpr ⟨mem_univ _,hne,he⟩⟩)


/-- The ceiling of log₂ u for u > 1, expressed without real logarithms. -/
theorem width (u : ℕ) (hu : 1 < u) :
    ∃ r : ℕ, 2^r < u ∧ u ≤ 2^(r+1) := by
  have ex : ∃ k : ℕ, u ≤ 2^k := ⟨u,Nat.lt_two_pow_self.le⟩
  have upper := Nat.find_spec ex
  have lower := @Nat.find_min _ _ ex
  cases e : Nat.find ex with
  | zero =>
    rw [e,pow_zero] at upper
    omega
  | succ r =>
    refine ⟨r,Nat.lt_of_not_ge (lower (m := r) ?_),?_⟩
    · rw [e]; exact Nat.lt_succ_self _
    · rwa [e] at upper

/-- All seeds can be chosen before the distinguished set is known.
The output order is fixed by the same numbering for the entire family. -/
theorem compress_family (P : Type) [Fintype P] (w : ℕ)
    (many : 1 < Fintype.card P) (pos : 0 < w) :
    ∃ (a b : ℕ) (enc : P ↪ Bits (a+1)) (num : Bits b ≃ Fin (2^b)),
      (2^a < Fintype.card P ∧ Fintype.card P ≤ 2^(a+1)) ∧
      (2*w^2 ≤ 2^b ∧ 2^b < 4*w^2) ∧
      Fintype.card (Bits (a+b)) < Fintype.card P * (4*w^2) ∧
      ∀ S : Finset P, S.card ≤ w →
      ∃ s : Bits (a+b), Set.InjOn (fun i => num (toeplitz s (enc i))) (S : Set P) := by
  have ww : 0 < w^2 := Nat.pow_pos pos
  obtain ⟨a,alo,ahi⟩ := width _ many
  obtain ⟨c,clo,chi⟩ := width (2*w^2) (by omega)
  let b := c+1
  have bhi : 2^b < 4*w^2 := by
    dsimp [b]
    rw [pow_succ]
    omega
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Bits (a+1)) by rwa [bit_count])
  let num : Bits b ≃ Fin (2^b) :=
    Fintype.equivOfCardEq (by rw [bit_count,Fintype.card_fin])
  refine ⟨a,b,enc,num,⟨alo,ahi⟩,⟨chi,bhi⟩,?_,?_⟩
  · rw [bit_count,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt alo bhi
  · intro S h
    obtain ⟨s,hs⟩ := compress w b (lt_of_lt_of_le (by omega) chi)
      (S.image enc) (card_image_le.trans h)
    refine ⟨s,?_⟩
    intro x hx y hy he
    exact enc.injective (hs (mem_image_of_mem enc hx)
      (mem_image_of_mem enc hy) (num.injective he))

#print axioms compress_family

#print axioms uniform_difference
#print axioms compress

end
end Hazard.Hash
