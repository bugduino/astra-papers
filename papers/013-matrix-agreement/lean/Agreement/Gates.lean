import Agreement.Channels
import Agreement.Counting

namespace Agreement
noncomputable section
open Finset Module
open scoped Classical

/-- An affine wire can read either sender, or any of the designated gate
outputs. Taking constants and sum gives negation and XOR over ZMod 2. -/
inductive Wiring (F : Type) (n : ℕ) (I : Type) [Field F] where
  | left (f : Mat F n → F)
  | right (g : Mat F n → F)
  | tap (i : I)
  | add (a b : Wiring F n I)
  | scale (c : F) (a : Wiring F n I)

namespace Wiring
variable {F I : Type} [Field F] {n : ℕ}

def value (A X : Mat F n) (z : I → F) : Wiring F n I → F
  | .left f => f A
  | .right g => g X
  | .tap i => z i
  | .add a b => value A X z a + value A X z b
  | .scale c a => c * value A X z a

theorem expand [Fintype I] (w : Wiring F n I) :
    ∃ (l r : Mat F n → F) (c : I → F),
      ∀ A X z, value A X z w = l A + r X + ∑ i, z i * c i := by
  induction w with
  | left f => exact ⟨f,0,0,by simp [value]⟩
  | right g => exact ⟨0,g,0,by simp [value]⟩
  | tap i => exact ⟨0,0,fun j => if i = j then 1 else 0,by simp [value]⟩
  | add a b ia ib =>
    obtain ⟨f,g,c,ha⟩ := ia
    obtain ⟨u,v,d,hb⟩ := ib
    refine ⟨f+u,g+v,c+d,?_⟩
    intro A X z
    simp only [value,ha,hb,Pi.add_apply,mul_add,sum_add_distrib]
    abel
  | scale k a ia =>
    obtain ⟨f,g,c,ha⟩ := ia
    refine ⟨k • f,k • g,k • c,?_⟩
    intro A X z
    simp only [value,ha,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem separate (w : Wiring F n Empty) :
    ∃ l r : Mat F n → F, ∀ A X, value A X Empty.elim w = l A + r X := by
  obtain ⟨l,r,c,h⟩ := expand w
  exact ⟨l,r,fun A X => by simpa using h A X Empty.elim⟩

def output (w : Fin n → Fin n → Wiring F n I) (A X : Mat F n) (z : I → F) : Mat F n :=
  Matrix.of (fun i j => value A X z (w i j))

theorem collect [Fintype I] (w : Fin n → Fin n → Wiring F n I) :
    ∃ (l r : Mat F n → Mat F n) (C : I → Mat F n),
      ∀ A X z, output w A X z = l A + r X + ∑ i, z i • C i := by
  choose l r c h using fun i j => expand (w i j)
  refine ⟨fun A => Matrix.of (fun i j => l i j A),fun X => Matrix.of (fun i j => r i j X),
    fun k => Matrix.of (fun i j => c i j k),?_⟩
  intro A X z
  ext i j
  simp only [output,Matrix.of_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  exact h i j A X z
end Wiring

variable {F : Type} [Field F] {n m : ℕ}
theorem doubled (l r : Mat F n → Mat F n) (C : Fin m → Mat F n)
    (a b : Fin m → Wiring F n Empty) :
    ∃ P : Predictor F (Mat F n) n (2*m), ∀ A X,
      P.eval A X = l A + r X +
        ∑ i, (Wiring.value A X Empty.elim (a i)*Wiring.value A X Empty.elim (b i)) • C i := by
  choose f g ha using fun i => Wiring.separate (a i)
  choose u v hb using fun i => Wiring.separate (b i)
  let e : Fin (2*m) ≃ Fin m ⊕ Fin m :=
    (finCongr (show 2*m = m+m by omega)).trans finSumFinEquiv.symm
  let L (A : Mat F n) := l A + ∑ i, (f i A * u i A) • C i
  let R (X : Mat F n) := r X + ∑ i, (g i X * v i X) • C i
  let F' := Sum.elim f u
  let G' := Sum.elim v g
  let C' := Sum.elim C C
  refine ⟨⟨L,R,F' ∘ e,G' ∘ e,C' ∘ e⟩,?_⟩
  intro A X
  change L A + R X + (∑ i, (F' (e i) A * G' (e i) X) • C' (e i)) = _
  rw [e.sum_comp (fun j => (F' j A * G' j X) • C' j), Fintype.sum_sum_type]
  simp only [ha,hb,mixed_gate,add_smul,sum_add_distrib,F',G',C',Sum.elim_inl,Sum.elim_inr,L,R]
  abel
end
end Agreement
