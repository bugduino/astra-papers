import Competitors
noncomputable section
namespace Candidate
open Finset
open scoped Classical
variable {R A : Type} [Fintype R] [DecidableEq R] [DecidableEq A] {I L : Finset R}
  {n r t : ℕ} {J : Fin n ↪ R}

namespace HalfCode
variable (C : HalfCode R A r)
def rivals (I L : Finset R) (S : R → Finset A) (t : ℕ) (x : ↥C.words) :=
  univ.filter (fun y : ↥C.words => kept I S y.val ∧ share t (C.read L) x y)

theorem rival_cost (s : Remaining I L J r)
    (hr : n+t=r) (hn : I.card = n) (x : ↥C.words) (S : R → Finset A)
    {θ : ℝ} (pos : 0 ≤ θ) (one : ∏ i ∈ I, θ * (S i).card ≤ 1) :
    ∑ y ∈ C.rivals I L S t x, θ^(diffAt (x.val ∘ J) (y.val ∘ J)).card ≤
    (2:ℝ)^L.card * 2^n := by
  let f (y : ↥C.words) := θ^(diffAt (x.val ∘ J) (y.val ∘ J)).card
  let good (T : Finset ↥L) (y : ↥C.words) :=
    kept I S y.val ∧ readRows T (C.read L y) = readRows T (C.read L x)
  let a := (univ : Finset (Finset ↥L)).filter (fun T => T.card = t)
  have E (T : Finset ↥L) (ht : T ∈ a) :
      ∑ y ∈ univ.filter (good T), f y ≤ (2:ℝ)^n := by
    let d (y : ↥C.words) := diffAt (x.val ∘ J) (y.val ∘ J)
    rw [← sum_fiberwise _ d f]
    have K (D : Finset (Fin n)) :
        ∑ y ∈ (univ.filter (good T)).filter (fun i => d i = D), f y ≤ 1 := by
      have F : (univ.filter (good T)).filter (fun i => d i = D) =
          C.competitors I S J x.val T D := by
        ext y
        simp only [competitors,good,mem_filter,d,HalfCode.read, and_assoc]
      have G (y) (hy : y ∈ C.competitors I S J x.val T D) : f y = θ^D.card := by
        unfold f
        rw [(mem_filter.mp hy).2.2.2]
      rw [F,sum_congr rfl G,sum_const,nsmul_eq_mul]
      exact C.competitors_cost s hr hn _ _ pos one (mem_filter.mp ht).2 D
    simpa [Fintype.card_finset] using sum_le_sum (s := univ) (fun D _ => K D)
  have B := sum_le_sum E
  rw [sum_const,nsmul_eq_mul] at B
  have K : (a.card : ℝ) ≤ (2:ℝ)^L.card := by
    have H := card_le_univ a
    rw [Fintype.card_finset,Fintype.card_coe] at H
    exact_mod_cast H
  apply le_trans _ (B.trans (mul_le_mul_of_nonneg_right K (by positivity)))
  simp only [rivals,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  have P (T : Finset ↥L) (_ : T ∈ a) : 0 ≤ if good T y then f y else 0 := by
    unfold f; split <;> positivity
  split
  · rename_i h
    obtain ⟨hy,T,hT,e⟩ := h
    have gy : good T y := ⟨hy,e.symm⟩
    simpa only [if_pos gy] using single_le_sum P (mem_filter.mpr ⟨mem_univ _,hT⟩ : T ∈ a)
  · exact sum_nonneg P
end HalfCode
end Candidate
