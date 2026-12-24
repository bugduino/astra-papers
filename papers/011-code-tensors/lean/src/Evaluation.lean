import From535
import Mathlib.LinearAlgebra.Lagrange

/-! The code used for the additive examples. Its alphabet is the field
indexing the variables. Circuit coefficients still belong to ℂ. -/
noncomputable section
namespace Candidate
open Finset Polynomial
open scoped Classical
variable {R K : Type} [Fintype R] [Fintype K] [Field K] [DecidableEq R]
variable {r : ℕ}

def evaluations (nodes : R ↪ K) (r : ℕ) : Finset (R → K) :=
  univ.filter (fun x => ∃ f : K[X], f.degree < r ∧ ∀ i, x i = f.eval (nodes i))

theorem mem_evaluations (nodes : R ↪ K) (x : R → K) :
    x ∈ evaluations nodes r ↔ ∃ f : K[X], f.degree < r ∧ ∀ i, x i = f.eval (nodes i) :=
  by simp [evaluations]

theorem half_evaluations (nodes : R ↪ K) (S : Finset R) (hs : S.card = r) :
    Function.Bijective (fun w : ↥(evaluations nodes r) => readRows S w.val) := by
  subst r
  constructor
  · intro w z e
    obtain ⟨f,hf,hw⟩ := (mem_evaluations _ _).mp w.property
    obtain ⟨g,hg,hz⟩ := (mem_evaluations _ _).mp z.property
    have H : f = g := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq S nodes.injective.injOn hf hg ?_
      intro i hi
      rw [← hw,← hz]
      exact congrFun e ⟨i,hi⟩
    exact Subtype.ext (funext fun i => by rw [hw,hz,H])
  · intro y
    let x (i : R) := if h : i ∈ S then y ⟨i,h⟩ else 0
    let f := Lagrange.interpolate S nodes x
    have hf : f.degree < S.card := Lagrange.degree_interpolate_lt x nodes.injective.injOn
    refine ⟨⟨fun i => f.eval (nodes i), (mem_evaluations _ _).mpr ⟨f,hf,fun _ => rfl⟩⟩,?_⟩
    funext i
    change eval (nodes i.val) f = y i
    unfold f
    rw [Lagrange.eval_interpolate_at_node x nodes.injective.injOn i.property]
    simp [x,i.property]

def evaluationCode (nodes : R ↪ K) (h : Fintype.card R = 2*r) : HalfCode R K r where
  size := h
  words := evaluations nodes r
  half := half_evaluations nodes

theorem evaluation_closed (nodes : R ↪ K) (h : Fintype.card R = 2*r) :
    ClosedUnder (inferInstance : AddCommGroup K) (evaluationCode nodes h) := by
  intro u hu v hv
  obtain ⟨f,hf,hw⟩ := (mem_evaluations _ _).mp hu
  obtain ⟨g,hg,hz⟩ := (mem_evaluations _ _).mp hv
  apply (mem_evaluations _ _).mpr
  exact ⟨f+g,degree_add_le _ _ |>.trans_lt (max_lt hf hg),fun i => by simp [hw,hz]⟩

end Candidate
