import Circuit

/-! The nonuniform endpoint of Ben Daniel, §14, question 1.
A circuit template has ordinary parameter inputs and ordered witness inputs.
Parameters are hardwired as constants in the circuit description; their
values are all available to the isolator. The template is fixed advice.
Output rows are padded with zero equations. -/
namespace Iso
noncomputable section

inductive Poly : (ℕ → ℕ) → Prop
  | input : Poly (fun n => n)
  | const (k : ℕ) : Poly (fun _ => k)
  | plus {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | times {f g} : Poly f → Poly g → Poly (fun n => f n * g n)

theorem Poly.comp {f g : ℕ → ℕ} (h : Poly f) (k : Poly g) :
    Poly (fun n => f (g n)) := by
  induction h with
  | input => exact k
  | const a => exact .const a
  | plus _ _ ih ik => exact .plus ih ik
  | times _ _ ih ik => exact .times ih ik

theorem Poly.mono {f : ℕ → ℕ} (h : Poly f) : Monotone f := by
  induction h with
  | input => exact monotone_id
  | const a => exact monotone_const
  | plus _ _ ih ik => exact fun _ _ h => Nat.add_le_add (ih h) (ik h)
  | times _ _ ih ik => exact fun _ _ h => Nat.mul_le_mul (ih h) (ik h)

variable {I P : Type}

def origin (I : Type) : V I := fun _ => false
def basis [DecidableEq I] (i : I) : V I := fun j => decide (i=j)

def coeff [DecidableEq I] (r : Row I) : V (Option I)
  | none => r.val (origin I)
  | some i => r.val (basis i) ^^ r.val (origin I)

def reads (P I : Type) : Bank (V P × V I) :=
  both (ports Prod.fst) (ports Prod.snd)

def accepts {r : ℕ} (a : Fin r → Row I) (x : V I) : Prop :=
  ∀ j, (a j).val x = false

def solution (h : V P × V I → Bool) (x : V P) (z : V I) : Prop := h (x,z) = true

/-- All circuit templates with L bounding parameter count, witness
count and gate count. Parameters may affect everything in the output.
The cost bound applies simultaneously to every template and arity. -/
def Explicit (C : ℝ) : Prop :=
  ∃ (p : ℕ → ℕ) (n₀ : ℕ), Poly p ∧
  ∀ (P I : Type) [Fintype P] [Fintype I] [DecidableEq I] (L : ℕ)
    (h : V P × V I → Bool), Fintype.card P ≤ L → Fintype.card I ≤ L →
    n₀ ≤ Fintype.card I → Sig (reads P I) L h →
    ∃ (s r : ℕ) (a : V P × V (Fin s) → Fin r → Row I),
      s ≤ p L ∧ r ≤ p L ∧
      Net (reads P (Fin s)) (p L) (ports (fun x (j : Fin r × Option I) =>
        coeff (a x j.1) j.2)) ∧
      ∀ x, (∃ z, solution h x z) → Flat (solution h x) →
        C / Fintype.card I ≤
          (D.avg (V (Fin s))).E (fun u =>
            bit (∃! z, solution h x z ∧ accepts (a (x,u)) z))

/-- Closure of polynomial-size circuits under existential witnesses.
There is one polynomial overhead for all two-input circuit verifiers.
This gives NP/poly ⊆ P/poly and in particular NP ⊆ P/poly. -/
def Projection : Prop :=
  ∃ p : ℕ → ℕ, Poly p ∧ ∀ (P I : Type) [Fintype P] [Fintype I] [DecidableEq I]
    (L : ℕ) (h : V P × V I → Bool), Fintype.card P ≤ L → Fintype.card I ≤ L →
    Sig (reads P I) L h →
    ∃ f : V P → Bool, Sig (ports id) (p L) f ∧
      ∀ x, f x = true ↔ ∃ z, solution h x z

def Endpoint : Prop := ∀ C : ℝ, 1 < C → Explicit C → Projection

end
end Iso
