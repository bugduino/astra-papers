import Arrays
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing

/-! A straight-line circuit with arbitrary shared wires and free affine
operations. A product can refer to any two affine combinations of all inputs
and earlier products. We keep the entire polynomial (including unwanted
degrees) at every intermediate gate. -/
noncomputable section
namespace Candidate
open MvPolynomial Finset

abbrev Poly (σ : Type) := MvPolynomial σ ℂ
variable {σ τ : Type}

inductive Available (L : List (Poly σ)) : Poly σ → Prop where
| wire {p} : p ∈ L → Available L p
| input (i : σ) : Available L (X i)
| scalar (a : ℂ) : Available L (C a)
| add {p q} : Available L p → Available L q → Available L (p+q)
| scale (a : ℂ) {p} : Available L p → Available L (a • p)

inductive Circuit : List (Poly σ) → Prop where
| start : Circuit []
| step {L p q} : Circuit L → Available L p → Available L q → Circuit ((p*q)::L)

def Costs (s : ℕ) (p : Poly σ) : Prop :=
  ∃ L, Circuit L ∧ L.length ≤ s ∧ Available L p

variable (f : Poly σ →ₐ[ℂ] Poly τ)
variable (hf : ∀ i : σ, Available ([] : List (Poly τ)) (f (X i)))

theorem Available.from_nil {p : Poly σ} (h : Available [] p) (L : List (Poly σ)) :
    Available L p := by
  induction h with
  | wire h => simp at h
  | input i => exact .input _
  | scalar a => exact .scalar _
  | add _ _ ih jh => exact .add ih jh
  | scale a _ ih => exact .scale _ ih

include hf in
theorem map_available {L : List (Poly σ)} {p} (h : Available L p) :
    Available (L.map f) (f p) := by
  induction h with
  | wire h => exact .wire (List.mem_map_of_mem h)
  | input i => exact (hf i).from_nil _
  | scalar a =>
    change Available _ (f (algebraMap ℂ (Poly σ) a))
    rw [AlgHom.commutes]
    exact .scalar _
  | add _ _ ih jh => rw [map_add]; exact .add ih jh
  | scale a _ ih => rw [map_smul]; exact .scale _ ih

include hf in
theorem map_circuit {L} (h : Circuit (σ := σ) L) : Circuit (L.map f) := by
  induction h with
  | start => exact .start
  | step _ hp hq ih =>
    rw [List.map_cons,map_mul]
    exact .step ih (map_available _ hf hp) (map_available _ hf hq)

include hf in
theorem map_costs {s p} (h : Costs (σ := σ) s p) : Costs s (f p) := by
  obtain ⟨L,hl,hlen,hp⟩ := h
  exact ⟨L.map f, map_circuit f hf hl, by simpa using hlen, map_available f hf hp⟩

theorem costs_rename {s : ℕ} (g : σ → τ) {p : Poly σ} (h : Costs s p) :
    Costs s (rename g p) :=
  map_costs (rename g) (fun i => by rw [rename_X]; exact .input _) h

def rescale (c : σ → ℂ) := aeval (fun i => c i • (X i : Poly σ)) (R := ℂ)

theorem costs_rescale {s : ℕ} (c : σ → ℂ) {p : Poly σ} (h : Costs s p) :
    Costs s (rescale c p) :=
  map_costs (rescale c) (fun i => by rw [rescale, aeval_X]; exact .scale _ (.input _)) h

def mult (c : σ → ℂ) (d : σ →₀ ℕ) := d.prod fun i n => (c i)^n

theorem mult_add (c : σ → ℂ) (d e : σ →₀ ℕ) :
    mult c (d+e) = mult c d * mult c e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

theorem mult_single (c : σ → ℂ) (i : σ) : mult c (Finsupp.single i 1) = c i := by
  unfold mult
  rw [Finsupp.prod_single_index (h := fun a k => c a ^ k) (pow_zero (c i)), pow_one]

theorem coeff_rescale (c : σ → ℂ) (d : σ →₀ ℕ) (p : Poly σ) :
    coeff d (rescale c p) = mult c d * coeff d p := by
  classical
  induction p using induction_on generalizing d with
  | C a =>
    rw [rescale,aeval_C]
    change coeff d (C a) = _
    by_cases h : d = 0
    · simp [h,mult]
    · simp [coeff_C,h,Ne.symm h]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add,hp,hq,mul_add]
  | mul_X p i hp =>
    have hX : rescale c (X i) = c i • X i := aeval_X _ i
    rw [map_mul,hX, mul_smul_comm, coeff_smul, smul_eq_mul, coeff_mul_X', coeff_mul_X']
    split
    next hi =>
      have hd : Finsupp.single i 1 ≤ d := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      have hd' := mult_add c (d-Finsupp.single i 1) (Finsupp.single i 1)
      rw [tsub_add_cancel_of_le hd, mult_single] at hd'
      rw [hp,hd']
      ring
    next => ring

variable {R Q : Type} [Fintype R]

def label (x : R → Q) : R × Q →₀ ℕ := ∑ i, Finsupp.single (i,x i) 1

def measured (p : Poly (R × Q)) (x : R → Q) := coeff (label x) p

theorem mult_label (c : R × Q → ℂ) (x : R → Q) :
    mult c (label x) = ∏ i, c (i,x i) := by
  unfold label
  classical
  induction (univ : Finset R) using Finset.induction_on with
  | empty => simp [mult]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi,mult_add,mult_single,ih]

theorem measure_rescale (c : R × Q → ℂ) (p : Poly (R × Q)) (x : R → Q) :
    measured (rescale c p) x = (∏ i, c (i,x i)) * measured p x := by
  rw [measured, coeff_rescale, mult_label, measured]

end Candidate
