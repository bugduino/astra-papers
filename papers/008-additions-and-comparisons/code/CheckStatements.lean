import Audit
/-!
A second formulation of the two conclusions using explicit products,
dot products and finite maxima. The statements below depend on the
word formats and program grammars. They expand the accuracy and
cost predicates without using the internal face or rank conditions.
-/
open Astra Finset Classical
namespace LiteralTest
noncomputable section
def Z {n} (F : Finset (Fin n → ℝ)) (x : Fin n → ℝ) :=
  ∑ y ∈ F, ∏ i : Fin n, x i ^ (if y i = 1 then 1 else 0 : ℕ)
def H {n} (F : Finset (Fin n → ℝ)) (ne : F.Nonempty) (x : Fin n → ℝ) :=
  (F.image (fun y => ∑ i, y i * x i)).max' (ne.image _)

lemma ordinary {n} (F : Finset (Fin n → ℝ)) : Z F = partition F := by
  funext x
  unfold Z partition weight
  apply sum_congr rfl
  intro y _
  apply prod_congr rfl
  intro i _
  split <;> simp_all

lemma actual {n} (F : Finset (Fin n → ℝ)) (ne : F.Nonempty) : Supports F (H F ne) := by
  intro x
  constructor
  · intro y hy
    exact le_max' _ _ (mem_image_of_mem (fun z => ∑ i, z i * x i) hy)
  · obtain ⟨y,hy,eq⟩ := mem_image.mp (max'_mem (F.image (fun y => ∑ i, y i * x i)) (ne.image _))
    exact ⟨y,hy,eq⟩

/-- At each charge s both universal circuit implications must hold. -/
def full {n} (F : Finset (Fin n → ℝ)) (ne : F.Nonempty) (bound : ℕ → Prop) :=
  ∀ (s : ℕ) (A : Set ((Fin n → ℝ) → ℝ)) (f : (Fin n → ℝ) → ℝ), f ∈ A →
  (Positive _ s A → ∀ K : ℝ, 1 ≤ K →
    (∀ X, (∀ i, 0 < X i) → Z F X / K ≤ f X ∧ f X ≤ K * Z F X) → bound s) ∧
  (Signed _ s A → ∀ b : ℝ, (∀ X, |H F ne X - f X| ≤ b) → bound s)

theorem table : ∃ n₀, ∀ n ≥ n₀, full (Study.words n) (Study.inhabited n)
    (fun s => n^4 ≤ (2^103*s*(Nat.log 2 n)^3)^3) := by
  refine ⟨Scales.threshold,fun n hn s A f hf => ⟨?_,?_⟩⟩
  · intro cp K hK hyp
    rw [ordinary] at hyp
    exact Study.addition_bound hn cp hf (K:=K) ⟨hK,hyp⟩
  · intro cs b he
    exact Study.signed_bound hn cs hf (actual _ _) he

theorem sat : ∀ ε : ℝ, 0 < ε → ∃ p₀, ∀ p ≥ p₀,
    full (CNF.flagged p) (Study.flagged_inhabited p) (fun s =>
      (5*(p:ℝ)+1)^(4/(1+Real.log 5/Real.log 2)-ε) ≤ s) := by
  intro ε he
  rw [← Study.alpha_identity]
  obtain ⟨p₀,hp₀⟩ := Study.encoded_sat ε he
  refine ⟨p₀,fun p hp s A f hf => ?_⟩
  obtain ⟨g,hg,hc,hs⟩ := hp₀ p hp
  constructor
  · intro cp K hK hyp
    rw [ordinary] at hyp
    exact hg.trans (Nat.cast_le.mpr (hc s A f K cp hf ⟨hK,hyp⟩))
  · intro cs b he'
    exact hg.trans (Nat.cast_le.mpr (hs s A f _ b cs hf (actual _ _) he'))
#print axioms table
#print axioms sat
end
end LiteralTest
