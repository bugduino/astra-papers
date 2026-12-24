import TileSolve
import TileGrid
noncomputable section
namespace Candidate.Row
open Finset
open scoped Classical
namespace Plan
variable {R A : Type} [Fintype R] [DecidableEq R] [AddCommGroup A] [Fintype A]
  [DecidableEq A] {S P I : R → Type} [∀ i, AddCommGroup (S i)]
  [∀ i, AddCommGroup (P i)] [∀ i, Fintype (S i)]
  (F : ∀ i, Plan A (S i) (P i) (I i)) {r : ℕ}
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
open Net

/-- All chambers use the same check relation. We allow all vertices of the
outer box as checks, so isolated check factors have only external ports. -/
theorem box (ha : ∀ i, (F i).additive) (M : LinearHalf R A r)
    (hq : 1 < Fintype.card A) (o : (Σ i, I i) ↪ ℕ) :
    ∃ D : Finset (Σ i, I i), ∀ (m : ℕ) (C : HalfCode R A r)
      (a : ((Σ i, I i) → Fin m) → ((Σ i, I i) → A))
      (b e : ((Σ i, I i) → Fin (m+1)) → ((Σ i, I i) → A)),
      ∃! z : ((((Σ i, I i) → Fin m) → (↥C.words × (∀ i, S i))) ×
          (((Σ i, I i) → Fin (m+1)) → Dual.checks (support F ha M))),
        Wired edge (fun t x => signal F C x - a t)
          (fun v y => Dual.port (support F ha M) y - b v) D e z.1 z.2 := by
  obtain ⟨D,hg,hf⟩ := opposite F ha M hq o
  refine ⟨D,?_⟩
  intro m C a b e
  have hc : Nonempty ↥C.words := Fintype.card_pos_iff.mp
    (by rw [C.word_count]; exact pow_pos (by omega) _)
  exact solve edge (fun t x => signal F C x - a t)
    (fun v y => Dual.port (support F ha M) y - b v) D o
    (fun t => (hf C (a t)).2) (fun v => hg (b v)) e edge_inj (time o) (precedes o)

end Plan
end Candidate.Row
