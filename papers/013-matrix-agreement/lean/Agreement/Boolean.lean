import Agreement.Gates
import Agreement.Applications
import Mathlib.FieldTheory.Finite.Basic
namespace Agreement
noncomputable section
open Finset Module
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {n m t : ℕ} {s ρ : ℝ}

/-- The first m gates are ANDs over the messages and affine wires.
The t further values may be arbitrary functions of the input pair,
a relaxation that includes every dependency on earlier ANDs. -/
def evaluate (a b : Fin m → Wiring F n Empty) (later : Fin t → Mat F n → Mat F n → F)
    (out : Fin n → Fin n → Wiring F n (Fin m ⊕ Fin t)) (A X : Mat F n) :=
  Wiring.output out A X (Sum.elim
    (fun i => Wiring.value A X Empty.elim (a i)*Wiring.value A X Empty.elim (b i))
    (fun j => later j A X))

omit [Fintype F] in
theorem compile_gates (a b : Fin m → Wiring F n Empty) (later : Fin t → Mat F n → Mat F n → F)
    (out : Fin n → Fin n → Wiring F n (Fin m ⊕ Fin t)) :
    ∃ (P : Predictor F (Mat F n) n (2*m)) (C : Fin t → Mat F n),
      ∀ A X, evaluate a b later out A X = P.eval A X + errorSum C later A X := by
  obtain ⟨l,r,D,hd⟩ := Wiring.collect out
  obtain ⟨P,hP⟩ := doubled l r (fun i => D (.inl i)) a b
  refine ⟨P,fun j => D (.inr j),?_⟩
  intro A X
  rw [evaluate,hd,Fintype.sum_sum_type,hP,← add_assoc (l A + r X)]
  rfl

/-- Corollary 5.3 with Boolean wires interpreted in the binary field. -/
theorem boolean_receiver (a b : Fin m → Wiring (ZMod 2) n Empty)
    (later : Fin t → Mat (ZMod 2) n → Mat (ZMod 2) n → ZMod 2)
    (out : Fin n → Fin n → Wiring (ZMod 2) n (Fin m ⊕ Fin t))
    (small : (t:ℝ) ≤ (1-s)*n^2) (sg : 0 < s) (s1 : s ≤ 1) (hn : 96/s ≤ (n:ℝ))
    (hp : 0 < ρ) (win : ρ ≤ (randomMat (ZMod 2) n).success (randomMat (ZMod 2) n)
      (fun A X => evaluate a b later out A X = A*X))
    (budget : cost (ZMod 2) ρ ≤ s^2*(n:ℝ)^2/1024) :
    max (s*(n:ℝ)^2/8) (s^3*ordinaryRank (ZMod 2) n/(48000*cost (ZMod 2) ρ)) ≤ (m:ℝ) := by
  obtain ⟨P,C,eq⟩ := compile_gates a b later out
  simp_rw [eq] at win
  have he := extra_gates P C later small sg s1 hn hp win budget
  have ha : 0 < cost (ZMod 2) ρ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have w := he.1
  have h := (le_div_iff₀ (by positivity : 0 < s^3)).mp he.2
  push_cast at w h
  apply max_le
  · linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h]
end
end Agreement
