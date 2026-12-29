import Toggle021
noncomputable section
namespace StrictRank
open Finset Matrix
open scoped Classical Matrix
variable {α : Type} [Fintype α]

theorem onRows (Y : Matrix α α ℝ) (s : Finset α)
    (hz : ∀ i j, i ∉ s → Y i j = 0) : Y.rank ≤ s.card := by
  let U : Matrix α s ℝ := Matrix.of fun i j => if j.val=i then 1 else 0
  let V : Matrix s α ℝ := Matrix.of fun i j => Y i.val j
  have he : Y = U * V := by
    ext x y
    simp only [U,V,Matrix.mul_apply,Matrix.of_apply]
    rw [sum_coe_sort s (fun i => (if i=x then (1:ℝ) else 0) * Y i y)]
    by_cases h : x ∈ s
    · simp [ite_mul,h]
    · simp [ite_mul,h,hz x y h]
  rw [he]
  exact (rank_mul_le_left U V).trans ((rank_le_card_width U).trans (by simp))

theorem restore (Y : Matrix α α ℝ) (w v a b : α → ℝ) :
    (mask Y (prodM (fun x => if a x ≠ 0 then 1 else 0)
                   (fun y => if b y ≠ 0 then 1 else 0))).rank ≤
      (mask Y (prodM (w*a) (v*b))).rank +
      (univ.filter fun i => w i = 0).card + (univ.filter fun i => v i = 0).card := by
  let f (c : α → ℝ) (i : α) : ℝ := if c i ≠ 0 then 1 else 0
  let g (c : α → ℝ) (i : α) := (c i)⁻¹
  let A := mask Y (prodM (f a) (f b))
  let D := mask (mask Y (prodM (w*a) (v*b))) (prodM (g (w*a)) (g (v*b)))
  let B := mask A (prodM (f w) (fun _ => 1))
  have hr : (A-B).rank ≤ (univ.filter fun i => w i = 0).card := by
    refine onRows _ _ fun i j hi => ?_
    have hw : w i ≠ 0 := by simpa using hi
    change A i j - A i j * (f w i * 1) = 0
    simp [f,hw]
  have hc : (B-D).rank ≤ (univ.filter fun i => v i = 0).card := by
    rw [← rank_transpose (B-D)]
    refine onRows _ _ fun i j hi => ?_
    have hv : v i ≠ 0 := by simpa using hi
    change (Y j i * (f a j * f b i)) * (f w j * 1) -
      (Y j i * ((w j * a j) * (v i * b i))) * ((w j * a j)⁻¹ * (v i * b i)⁻¹) = 0
    by_cases ha : a j = 0
    · simp [f,ha]
    by_cases hb : b i = 0
    · simp [f,hb]
    by_cases hw : w j = 0
    · simp [f,hw]
    simp [f,hv,ha,hb,hw]
    field_simp
    ring
  have ident : A = D + (A-B) + (B-D) := by abel
  change A.rank ≤ _
  rw [ident]
  exact (StrictRank.rank_add _ _).trans (Nat.add_le_add
    ((StrictRank.rank_add _ _).trans (Nat.add_le_add (scaledRank _ _ _) hr)) hc)
end StrictRank
