import RankBlocks
import ProductLevel

noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A] {I L : Finset R}
  {n r t : ℕ} {J : Fin n ↪ R}

def productLoss (q m n : ℕ) : ℝ :=
  (((Nat.log 2 q : ℝ)+1)^n)^2 * (4^n * selectCost m n)

namespace HalfCode
variable (M : HalfCode R A r)
def level (u : R → A → ℂ) (k : I → GroupIndex A) (i : R) :=
  if h : i ∈ I then rankBlock (u i) (k ⟨i,h⟩) else univ

def indexOf (I : Finset R) (u : R → A → ℂ) (x : R → A) (i : ↥I) :=
  groupIndex (u i.val) (x i.val)

omit [Fintype R] [DecidableEq A] in
theorem level_iff (u : R → A → ℂ) (k : I → GroupIndex A) (x : R → A) :
    kept I (level u k) x ↔ indexOf I u x = k := by
  constructor
  · intro h
    funext i
    simpa [level,rankBlock,i.property,indexOf] using h i.val i.property
  · intro e i hi
    simpa [level,rankBlock,hi,indexOf] using congrFun e ⟨i,hi⟩

theorem product_bound (s : Remaining I L J r)
    (hr : n+t=r) (hn : I.card = n)
    (u : R → A → ℂ) (unit : ∀ i ∈ I, mass (u i) = 1)
    (x : (↥L → A) × (Fin n → A) → ℂ) {p : ℝ} (hp : 0 ≤ p) (cap : RowCap t x p) :
    (∑ i : ↥M.words, block u I i.val * ‖x (M.read L i,i.val ∘ J)‖)^2 ≤
      productLoss (Fintype.card A) L.card n * p * mass x := by
  let f (i : ↥M.words) := block u I i.val * ‖x (M.read L i,i.val ∘ J)‖
  let T := ↥I → GroupIndex A
  let tag (i : ↥M.words) := indexOf I u i.val
  let g (k : T) := ∑ i ∈ univ.filter (fun i => tag i = k), f i
  have E (k : T) : (g k)^2 ≤ 4^n * selectCost L.card n * p * mass x := by
    have H (i : R) (hi : i ∈ I) (b : A) (hb : b ∈ level u k i) :
        ‖u i b‖^2 * (level u k i).card ≤ 2 := by
      rw [level,dif_pos hi] at hb ⊢
      simpa [unit i hi] using rank_cap _ _ _ hb
    have B := M.product_level s hr hn _ u H x hp cap
    have D : univ.filter (fun i => tag i = k) = M.subsetWords I (level u k) := by
      ext i
      simp only [subsetWords,mem_filter,level_iff,tag]
    unfold g
    rw [D,← sum_coe_sort]
    exact B
  have B := sum_squared g
  rw [show (∑ k, g k) = ∑ i, f i from sum_fiberwise univ tag f] at B
  have F := sum_le_sum (s := univ) (fun k _ => E k)
  rw [sum_const,card_univ,nsmul_eq_mul] at F
  apply B.trans
  apply (mul_le_mul_of_nonneg_left F (Nat.cast_nonneg _)).trans
  have tc : Fintype.card T = (Nat.log 2 (Fintype.card A)+1)^n := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hn]
  rw [tc,productLoss]
  push_cast
  exact le_of_eq (by ring)
end HalfCode
end Candidate
