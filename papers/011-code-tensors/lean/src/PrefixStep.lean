import Codes
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
variable {X P A : Type} [Fintype X] [Fintype A]

def extending (f : X → P) (g : X → A) (x : X) :=
  (univ.filter fun y => f y = f x).image g

def countAt (f : X → P) (x : X) := (univ.filter fun y => f y = f x).card

omit [Fintype A] in
theorem count_next (f : X → P) (g : X → A) (x : X) {n : ℕ}
    (h : ∀ y, countAt (fun z => (f z,g z)) y = n) :
    countAt f x = (extending f g x).card * n := by
  let T := univ.filter (fun y => f y = f x)
  have E (a : A) (ha : a ∈ T.image g) : (T.filter (fun z => g z = a)).card = n := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    rw [← h y]
    unfold countAt T
    congr 1
    ext z
    simp [(mem_filter.mp hy).2]
  have F := card_eq_sum_card_fiberwise (s := T) (t := T.image g) (f := g)
    (fun z hz => mem_image.mpr ⟨z,hz,rfl⟩)
  change T.card = (T.image g).card * n
  exact F.trans ((sum_congr rfl E).trans (by simp))

theorem count_jump {q a b n : ℕ} (hq : 1 < q) (ha : q^a = n * q^b)
    (hn : 0 < n) (hu : n ≤ q) : n = 1 ∨ n = q := by
  by_cases he : a ≤ b
  · have H := pow_le_pow_right₀ hq.le he
    rw [ha] at H
    have := le_of_mul_le_mul_right (H.trans_eq (one_mul _).symm)
      (pow_pos (show 0 < q by omega) b)
    omega
  · have H := pow_le_pow_right₀ hq.le (show b+1 ≤ a by omega)
    rw [ha,pow_succ'] at H
    exact Or.inr (Nat.le_antisymm hu (le_of_mul_le_mul_right H
      (pow_pos (show 0 < q by omega) b)))

theorem one_letter (f : X → P) (g : X → A) (x : X) (hq : 1 < Fintype.card A)
    {a b : ℕ} (hp : countAt f x = Fintype.card A ^ a)
    (hn : ∀ y, countAt (fun z => (f z,g z)) y = Fintype.card A ^ b) :
    (extending f g x).card = 1 ∨ extending f g x = univ := by
  have H := count_next f g x hn
  have Y : 0 < (extending f g x).card :=
    card_pos.mpr ⟨_,mem_image.mpr ⟨x,by simp,rfl⟩⟩
  rcases count_jump hq (hp.symm.trans H) Y (card_le_univ _) with he|he
  · exact Or.inl he
  · exact Or.inr (eq_univ_of_card _ he)
end Candidate.Row
