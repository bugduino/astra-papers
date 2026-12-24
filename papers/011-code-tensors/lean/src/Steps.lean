import PrefixStep
import WholeLetter
import CodePrefix
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A]
  {S P : R → Type} [∀ i, AddCommGroup (S i)] [∀ i, AddCommGroup (P i)]
  (F : ∀ i, Scheme A (S i) (P i))

variable [Fintype A] [DecidableEq A] [∀ i, Fintype (S i)] {r : ℕ}

def observe (C : HalfCode R A r) (c : ℝ) (x : ↥C.words × (∀ i, S i)) :=
  view F c (encode F (x.1.val,x.2))

theorem prefix_power (h : ∀ i, (F i).wholeLetters) (c : ℝ) (r : ℕ) :
    ∃ n : ℕ, ∀ C : HalfCode R A r, ∀ x, countAt (observe F C c) x = Fintype.card A ^ n := by
  choose e he using fun i => h i c
  refine ⟨r-(qualified F c).card + ∑ i, e i,?_⟩
  intro C x
  rw [countAt,card_filter,Fintype.sum_prod_type,pow_add,← prod_pow_eq_pow_sum]
  simp_rw [← he]
  refine Eq.trans ?_ (prefix_count F C c x.1 x.2)
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro z _
  apply Scheme.mask_eq; rfl

theorem step_constant {q a b n : ℕ} (hq : 1 < q) (H : q^a = n * q^b)
    (hn : 0 < n) (hu : n ≤ q) : n = if a ≤ b then 1 else q := by
  have p := pow_pos (show 0 < q by omega) b
  split
  · rename_i e
    have l := pow_le_pow_right₀ hq.le e
    rw [H] at l
    have := le_of_mul_le_mul_right (l.trans_eq (one_mul _).symm) p
    omega
  · rename_i e
    have l := pow_le_pow_right₀ hq.le (show b+1 ≤ a by omega)
    rw [H,pow_succ'] at l
    exact Nat.le_antisymm hu (le_of_mul_le_mul_right l p)

/-- At every old observation the number of possible next letters
is the same for every code with this half-projection property. -/
theorem one_step (h : ∀ i, (F i).wholeLetters) (c d : ℝ) (r : ℕ)
    (hq : 1 < Fintype.card A) :
    ∃ k : ℕ, (k=1 ∨ k=Fintype.card A) ∧
    ∀ C : HalfCode R A r, ∀ g : (↥C.words × (∀ i, S i)) → A,
    (∀ x y, observe F C d x = observe F C d y ↔
      observe F C c x = observe F C c y ∧ g x = g y) →
    ∀ x, (extending (observe F C c) g x).card = k := by
  obtain ⟨a,ha⟩ := prefix_power F h c r
  obtain ⟨b,hb⟩ := prefix_power F h d r
  refine ⟨if a ≤ b then 1 else Fintype.card A,by split <;> simp,?_⟩
  intro C g H x
  have E (y) : countAt (fun z => (observe F C c z,g z)) y = Fintype.card A ^ b := by
    rw [← hb C y]
    unfold countAt
    congr 1
    ext z
    simp [H]
  have K := count_next (observe F C c) g x E
  rw [ha C x] at K
  have N : 0 < Fintype.card A^a := pow_pos (by omega) _
  rw [K] at N
  exact step_constant hq K (Nat.pos_of_mul_pos_right N) (card_le_univ _)
end Candidate.Row
