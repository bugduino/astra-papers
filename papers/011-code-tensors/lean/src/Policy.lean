import Factors
import AdaptOne
import RowRemoval

/-! Histories are stored newest first. Coordinate 0 is contracted last.
The rejection matrix at that step can see exactly the tail of the history. -/
noncomputable section
namespace Candidate.Mask
open Finset
open scoped ComplexConjugate Classical
variable {Q : Type} [Fintype Q] {n b : ℕ}

abbrev Plan (Q : Type) (n : ℕ) := sample Q n → Bra Q n

def appendDraw (p : Law) (v : Plan Q n) (D : sample Q n → Q × Q → ℂ) : Plan Q (n+1) :=
  fun ω => push (adjusted p (D (tail ω)) (ω 0)) (v (tail ω))

inductive Allowed (p : Law) (b : ℕ) : {n : ℕ} → Plan Q n → Prop where
  | start (v : Plan Q 0) : Allowed p b v
  | step {n : ℕ} {v : Plan Q n} (past : Allowed p b v) (D : sample Q n → Q × Q → ℂ)
      (hp : ∀ h, Letter.IsProj (D h)) (size : ∀ h, mass (D h) ≤ b) :
      Allowed p b (appendDraw p v D)

omit [Fintype Q] in
theorem tail_push {D : Type} (a : D) (x : Fin n → D) : tail (push a x) = x := by
  funext i; simp [tail,push]

theorem remove_parts (p : Law) (q : Q) (sets : Fin b → Fin n → Prop)
    (F : Fin b → labels Q n → ℂ) :
    ∃ v : Plan Q n, Allowed p b v ∧
      ∀ ω i, (∃ k, sets i k) → part q (sets i) (v ω) (F i) = 0 := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ => 0,.start _,fun _ _ ⟨k,_⟩ => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨v,hv,prev⟩ := ih (fun i k => sets i k.succ) (fun i t => F i (push q t))
    let V := fun (h : sample Q n) (i : Fin b) (a : Q) =>
      part q (tail (sets i)) (v h) (fun t => F i (push a t))
    obtain ⟨D,hp,hc,hf⟩ := Letter.choose_matrices (fun _ => univ) V (b := b)
      (fun _ => by simp)
    refine ⟨_,.step hv D hp hc,?_⟩
    intro ω i active
    rw [part,appendDraw,tail_push]
    by_cases h : sets i 0
    · rw [if_pos h]
      change cross (adjusted p (D (tail ω)) (ω 0)) (V (tail ω) i) = 0
      rw [adjusted,← Letter.adjoint (hp (tail ω)),hf _ i (mem_univ _),sub_self]
      simp [cross]
    · rw [if_neg h]
      apply prev (tail ω) i
      obtain ⟨k,hk⟩ := active
      refine Fin.cases (motive := fun m => sets i m → ∃ k : Fin n, sets i k.succ)
        (fun hu => False.elim (h hu)) (fun k he => ⟨k,he⟩) k hk

theorem remove_products (p : Law) (q : Q) (sets : Fin b → Fin n → Prop)
    (active : ∀ i, ∃ k, sets i k) (F : Fin b → labels Q n → ℂ)
    (hf : ∀ i, localOn (sets i) (F i)) :
    ∃ v : Plan Q n, Allowed p b v ∧ ∀ ω i (g : labels Q n → ℂ),
      localOn (fun k => ¬sets i k) g → consume (v ω) (fun t => F i t * g t) = 0 := by
  obtain ⟨v,hv,kill⟩ := remove_parts p q sets F
  refine ⟨v,hv,?_⟩
  intro ω i g hg
  rw [consume_product q _ _ _ _ (hf i) hg,kill _ _ (active i),zero_mul]

end Candidate.Mask
