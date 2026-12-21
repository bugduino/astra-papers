import ReductionPrefix
import ReductionMask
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

abbrev Coord (x : Instance) := Cubic.J (idx x) (N x)
def part (x : Instance) (j : Coord x) : ℤ := mask (prefixBits x) j

lemma dim (x : Instance) : Radix.size (Coord x) = N x :=
  (rsize _).trans (Cubic.full (fit x)).1

theorem construct : Emits cfg part :=
  maskTime (l:=size) (u:=prefixBits) layout.m prefixTime layout.m layout.tags layout.output
    (tailDomain layout parameters.1 parameters.2 fit)

lemma extension_iff {A B C : Type} {m L : ℕ} (q : Bits L) (h : 5*L+1 ≤ m)
    (F : Finset (V (Layout A B C (Fin m)))) :
    (∃ v ∈ F, matchesWord v (fun j => mask q j)) ↔
      (pinned F (lockExtra B A C h) (CNF.lock q)).Nonempty := by
  simp only [Finset.Nonempty,pinned,Finset.mem_filter,matches_iff q h]

def completes (x : Instance) (f : ℕ → ℤ) :=
  ∃ v ∈ (Cubic.canonical (idx x)).family (fit x),
    matchesWord v (fun j => f (Radix.key _ j))

theorem correct (x : Instance) (f : ℕ → ℤ) (e : ∀ j, f (Radix.key _ j) = part x j) :
    completes x f ↔ ∃ z, CNF.Satisfies x.F z := by
  unfold completes
  rw [funext e]
  exact (extension_iff (prefixBits x) (tailFit (fit x))
    ((Cubic.canonical (idx x)).family (fit x))).trans (Cubic.reduction x.F).2
#print axioms correct
#print axioms construct
end
end PriceTime.Extension
