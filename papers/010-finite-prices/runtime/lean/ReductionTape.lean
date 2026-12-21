import ReductionInput
namespace PriceTime.Extension
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Cubic.index Cubic.canonical
variable {α : Type} {Γ : Ctx α}

open PriceTime.Binary

/-- The third tape here contains the formula, rather than coins.
    The two unary tapes give the dimensions of the clause array. -/
def formulaTape (x : Instance) := pad (dataBits x.n x.c) (input x)
def Runs (s : Sampler) (P : ℕ → ℕ) (x : Instance) (f : ℕ → ℤ) :=
  (∃ t ≤ P (x.n+x.c), Meter.Sample s (marks x.n) (marks x.c) (formulaTape x) (stream f (N x)) t) ∧
  parseMany (N x) (stream f (N x)) = ((List.range (N x)).map f,[])

theorem realize {I : Instance → Type} [∀ x,Radix (I x)] (v : ∀ x,I x → ℤ)
    (len : ∀ x, Radix.size (I x) = N x) (h : Emits cfg v) :
    ∃ s P, Poly P ∧ ∀ x : Instance, ∃ f, Runs s P x f ∧ ∀ j, f (Radix.key _ j)=v x j := by
  obtain ⟨w,m,a,p,hp,g⟩ := h
  obtain ⟨q,hq,r⟩ := data.2
  obtain ⟨c,e,⟨b,hb,k⟩,_⟩ := data.1
  let z := fun a => a+1+p a+q a+b a
  have hz : Poly z := (((Poly.var.sum (.num 1)).sum hp).sum hq).sum hb
  refine ⟨⟨c,w⟩,_,budgetPoly hz,fun x => ⟨_,⟨?_,stream_ok ..⟩,a x⟩⟩
  let y := x.n+x.c
  have K : dataBits x.n x.c ≤ q y := r x
  have C : c.time [x.n,x.c] ≤ b y := k x
  have W : w.cost [input x,x.n,x.c] ≤ p y := g x
  have f := sample_ok ⟨c,w⟩ x.n x.c (dataBits x.n x.c) (input x) (z y)
    (e x) (inputFits x) (by unfold z y; omega) (by unfold z y; omega)
    (by unfold z; omega) (C.trans (by unfold z; omega)) (W.trans (by unfold z; omega))
  have L : w.len.run [input x,x.n,x.c] = N x := (m x).trans (len x)
  dsimp only at f
  rw [L] at f
  exact Meter.sampler f

theorem formulaUnique {x y : Instance} (n : x.n=y.n) (c : x.c=y.c)
    (h : formulaTape x = formulaTape y) : x=y := by
  have d : input x=input y := (read_pad _ _ (inputFits x)).symm.trans
    ((congrArg value h).trans (read_pad _ _ (inputFits y)))
  cases x; cases y
  dsimp only [input] at d n c
  subst_vars
  cases (Radix.inj _) d
  rfl
end
end PriceTime.Extension
