import RowColors
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {A C V : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  [Fintype V] [DecidableEq V] {n : ℕ}

theorem paint_avg (lab : V → Fin n → A) (e : V → V → Prop) {K : ℕ} {θ : ℝ} (pos : 0 < θ)
    (low : 1 ≤ θ * Fintype.card C)
    (bound : ∀ i, ∑ j ∈ neighbours e i, θ^(diffAt (lab i) (lab j)).card ≤ K)
    (i : V) :
    ∑ f : Fin n → A → C, (neighbours (fun j k => e j k ∧ paint f (lab j) = paint f (lab k)) i).card
      ≤ Fintype.card (Fin n → A → C) * K := by
  let G := fun j => univ.filter (fun f : Fin n → A → C => paint f (lab i) = paint f (lab j))
  have E : ∑ f : Fin n → A → C,
      (neighbours (fun j k => e j k ∧ paint f (lab j) = paint f (lab k)) i).card =
      ∑ j ∈ neighbours e i, (G j).card := by
    simp only [neighbours,G,card_filter,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases h : j ≠ i ∧ e i j
    · simp [h.1,h.2]
    · simp [← and_assoc,h]
  rw [E]
  have F := sum_le_sum (s := neighbours e i)
    (fun j _ => paint_count pos low (lab i) (lab j))
  rw [← mul_sum] at F
  exact_mod_cast F.trans (mul_le_mul_of_nonneg_left (bound i) (Nat.cast_nonneg _))

namespace HalfCode
variable {R : Type} [Fintype R] [DecidableEq R] {I L : Finset R}
  {r t : ℕ} {J : Fin n ↪ R} (M : HalfCode R A r)
def subsetWords (I : Finset R) (S : R → Finset A) :=
  univ.filter (fun x : ↥M.words => kept I S x.val)

omit [Fintype A] in
theorem subset_cost (s : Remaining I L J r)
    (hr : n+t=r) (hn : I.card = n) (S : R → Finset A)
    {θ : ℝ} (pos : 0 ≤ θ) (one : ∏ i ∈ I, θ * (S i).card ≤ 1) :
    let V := M.subsetWords I S
    let u := fun i : ↥V => M.read L i.val
    let lab := fun i : ↥V => i.val.val ∘ J
    ∀ x : ↥V, ∑ y ∈ neighbours (share t u) x, θ^(diffAt (lab x) (lab y)).card ≤
    ((2^L.card * 2^n : ℕ) : ℝ) := by
  intro V u lab x
  let f (z : ↥M.words) := θ^(diffAt (lab x) (z.val ∘ J)).card
  change ∑ y ∈ neighbours (share t u) x, f y.val ≤ _
  rw [← sum_image (f := f) (g := fun y : ↥V => y.val) Subtype.val_injective.injOn]
  push_cast
  apply le_trans _ (M.rival_cost s hr hn x.val S pos one)
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp y.property).2,(mem_filter.mp hy).2.2⟩
  · intro j _ _; positivity

end HalfCode
end Candidate
