import Moving535
noncomputable section
namespace Candidate
open Finset Filter
open scoped Classical

/-- Only uncontracted inputs on 2t rows. The circuit budget here concerns
the original x. Its grouped tensor powers need not have that budget. -/
def SignedMoving : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ β : ℝ, 0 < β ∧ ∃ t₀ h₀ : ℕ,
    ∀ h : ℕ, h₀ ≤ h → ∀ t : ℕ, t₀ ≤ t → t ≤ Nat.sqrt h →
    let q := 2 ^ (2*h)
    ∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = 2*t →
    ∀ x : ArrayOn L (Fin q),
      x ∈ closure {x | Arithmetic ⌊(q : ℝ)^A⌋₊ ⌊(q : ℝ)^(β*t)⌋₊ x} →
      ∀ᶠ n : ℕ in atTop, SignedCap t (tensorEntries x n)
        (((q : ℝ)^(-β*t) * (q : ℝ)^t * mass x)^n)

theorem signed_to_partial {h t : ℕ} (hh : 0 < h) (ht : t ≤ Nat.sqrt h)
    {R : Type} [Fintype R] [DecidableEq R] (size : Fintype.card R = 2*t)
    (x : ArrayOn R (Fin (2^(2*h)))) {p : ℝ} (pos : 0 ≤ p)
    (E : ∀ᶠ n : ℕ in atTop, SignedCap t (tensorEntries x n) (p^n)) :
    PartialCap t x p := by
  letI : Field (Fin (2^(2*h))) := alphabetField hh
  letI : AddCommGroup (Fin (2^(2*h))) := (alphabetField hh).toRing.toAddCommGroup
  let e := (Fintype.equivFinOfCardEq size).toEmbedding
  let nodes := (e.trans (Fin.castLEEmb (Nat.mul_le_mul_left 2 ht))).trans (nodesFor h)
  intro D hd
  exact (additiveReference nodes size).fixed_rate D hd x pos E

theorem arith_enlarge {A R : Type} [Fintype R] {s K s' K' : ℕ}
    (hs : s ≤ s') (hk : K ≤ K') {x : ArrayOn R A} (hx : x ∈ closure {x | Arithmetic s K x}) :
    x ∈ closure {x | Arithmetic s' K' x} := by
  apply closure_mono _ hx
  intro y hy
  obtain ⟨ι,fi,p,hp,hc,he⟩ := hy
  refine ⟨ι,fi,p,hp.trans hk,?_,he⟩
  intro i
  obtain ⟨lst,cc,le,ok⟩ := hc i
  exact ⟨lst,cc,le.trans hs,ok⟩

end Candidate
