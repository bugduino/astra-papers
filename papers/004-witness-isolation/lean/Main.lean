import Encoded
import Unroll
import Endpoint

/-! The leading constant for explicit affine witness isolation. -/
namespace Iso
noncomputable section

abbrev Language := (n : ℕ) → V (Fin n) → Prop

/-- A fixed finite-control, binary, one-tape verifier with a polynomial
witness length and polynomial clock. It reads a self-delimiting input
and witness on either side of the initial head. -/
def NP (A : Language) : Prop :=
  ∃ (q : ℕ) (M : Tape.Machine (Fin q)) (w t : ℕ → ℕ),
    Poly w ∧ Poly t ∧ ∀ n (x : V (Fin n)),
    A n x ↔ ∃ z : V (Fin (w n)), Tape.verify M (t n) (x,z) = true

/-- A polynomial-size verifier family, without uniformity. -/
def CircuitNP (A : Language) : Prop :=
  ∃ p : ℕ → ℕ, Poly p ∧ ∀ n,
    ∃ (w : ℕ) (h : V (Fin n) × V (Fin w) → Bool),
      w ≤ p n ∧ n ≤ p n ∧ Sig (reads (Fin n) (Fin w)) (p n) h ∧
        ∀ x, A n x ↔ ∃ z, solution h x z

/-- One ordinary circuit per length, with n ordered input bits, no
additional literal slots, and at most p(n) two-input gates. -/
def Ppoly (A : Language) : Prop :=
  ∃ p : ℕ → ℕ, Poly p ∧ ∀ n,
    ∃ g : Description.Program (Fin 0) (Fin n) (p n),
      ∀ x, A n x ↔ Description.eval g (origin _,x) = true

theorem verify_family {A : Language} (h : NP A) : CircuitNP A := by
  obtain ⟨q,M,w,t,hw,ht,hf⟩ := h
  have hp := (Poly.input.plus hw).plus (Tape.poly_time (Fintype.card (Fin q)) ht)
  refine ⟨_,hp,fun n => ⟨w n,Tape.verify M (t n),?_,?_,?_,hf n⟩⟩
  · exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · exact (Tape.simulation M n _ _).allow (Nat.le_add_left _ _)

theorem decide_family (h : Projection) {A : Language} (ha : CircuitNP A) : Ppoly A := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,ha⟩ := ha
  refine ⟨_,hp.comp hq,fun n => ?_⟩
  obtain ⟨w,g,hw,hn,hg,hsol⟩ := ha n
  obtain ⟨f,hs,hh⟩ := h (Fin n) (Fin w) (q n) g
    (by simpa using hn) (by simpa using hw) hg
  have hu : Sig (reads (Fin 0) (Fin n)) (p (q n)) (fun a => f a.2) := by
    apply Sig.subst hs Prod.snd
    rintro _ ⟨i,rfl⟩
    exact .inl (.inr ⟨i,rfl⟩)
  obtain ⟨c,hc⟩ := Description.realize hu
  refine ⟨c,fun x => ?_⟩
  rw [hc]
  exact (hsol x).trans (hh x).symm

theorem circuit_endpoint {C : ℝ} (hc : 1 < C) (h : Description.Isolator C) :
    ∀ A : Language, CircuitNP A → Ppoly A :=
  fun _ => decide_family (endpoint C hc (Description.specialize h))

/-- Ben Daniel, §14, question 1, for every fixed C > 1. -/
theorem witness_isolation (C : ℝ) (hc : 1 < C) (h : Description.Isolator C) :
    ∀ A : Language, NP A → Ppoly A :=
  fun A ha => circuit_endpoint hc h A (verify_family ha)

end
end Iso
#print axioms Iso.witness_isolation
#print axioms Iso.circuit_endpoint
