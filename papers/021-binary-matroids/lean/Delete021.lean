import Concentration021
noncomputable section
namespace StrictRank
open Finset Matrix Features021 Groups021 Patterns021 Scales021
open scoped Classical symmDiff Matrix
variable {E B I J : Type} [Fintype E] [Fintype B] [Fintype I] {t d l : ℕ}

/-- Common deletion bound written directly for the surviving support rectangles. -/
theorem support_deleted (test : I → E → Bit) (tw : I → Word E B → Bit)
    (aff : ∀ a, ∃ (w : Word E B) (c : Bit), ∀ y, tw a y = dotW w y + c)
    (exp : Expansion (edge test) t d (128*d)) (ht : 2*d ≤ t)
    (h : Size (Fintype.card E) (Fintype.card B) (Fintype.card I) (ball I t).card d l)
    [Fintype J] (hr : Fintype.card J ≤ l^(8*d))
    (a b : J → Word E B → ℝ) (ha : ∀ j x, 0 ≤ a j x) (hb' : ∀ j x, 0 ≤ b j x)
    (small : (mask (trunc (walsh E B) (chars test tw) (ball I t))
      (Matrix.of fun x y => ∑ j, a j x * b j y)).rank ≤ l^(128*Fintype.card E-8192*d)) :
    let Y := trunc (walsh E B) (chars test tw) (ball I t)
    let n := Fintype.card E
    ∃ (w v : Word E B → ℝ),
      (univ.filter fun i => w i = 0).card ≤ Fintype.card J * mass n d l ∧
      (univ.filter fun i => v i = 0).card ≤ Fintype.card J * mass n d l ∧
      ∀ j, (mask Y (prodM (fun x => if w x ≠ 0 ∧ a j x ≠ 0 then 1 else 0)
                         (fun y => if v y ≠ 0 ∧ b j y ≠ 0 then 1 else 0))).rank ≤ l^(128*n-8192*d) := by
  dsimp only
  obtain ⟨w,v,h1,h2,h3⟩ := (support test tw aff exp ht h hr a b ha hb' small).2
  refine ⟨w,v,h1,h2,fun j => ?_⟩
  let Y := trunc (walsh E B) (chars test tw) (ball I t)
  have he := restore Y 1 1 (w * a j) (v * b j)
  simp at he
  simpa only [Pi.mul_apply, mul_ne_zero_iff] using he.trans (h3 j)
end StrictRank
