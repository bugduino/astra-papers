import PricePrograms
import LocalProof

namespace Astra.Finite.Fixed
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable {i B N : ℕ}

def generate (i N B : ℕ) (u : Fair (Sims i N B)) :=
  let z := decode (seeds _ _ _ _) (Radix.enum (Sims i N B)).symm u
  let T := grid (depthCap (Domain i N) B)
  integerEval (primary i N) z (groupInts (fixed i))
    (chargeInt (field i N) ((instanceData i).report z.1.2)
      (lockSize (Domain i N) (Labels i) 1 T (d i)))

theorem generate_eq (i N B : ℕ) (u : Fair (Sims i N B)) (j : Domain i N) :
    (generate i N B u j : ℝ) = roll i N B u j :=
  placed_eq (instanceData i) (bridge i N) (groupInts (fixed i))
    (groupInts_eq (fixed i) (capacity i)) (depthCap (Domain i N) B)
    (decode (seeds _ _ _ _) (Radix.enum (Sims i N B)).symm u) j

theorem main (big : 4096*Cubic.M 0 ≤ N) :
    let i := Cubic.index N
    Fintype.card (Domain i N) = N ∧ N ≤ 2^243*r i ∧
    (∀ x, word x ∈ language i N ↔ formula x) ∧
    (∀ j, (scope i N j).card ≤ 16399) ∧
    (∀ x, (∑ j ∈ univ.filter (fun j => x ∈ scope i N j), (banned i N j).card) ≤
      160*2^16399) ∧ (∑ j, (banned i N j).card) ≤ N*2^16399 ∧
    ∀ B, N ≤ B →
      bitsFor (Sims i N B) ≤ seedBound N ((B+2)*(2*N+1))+1 ∧
      (∀ x, Short N B (roll i N B x)) ∧
      ∀ K, 1 ≤ K → K ≤ tolerance B →
      ∀ f : Fn (Domain i N), ∀ depth leaves, Rational (Domain i N) depth leaves f →
        (depth ≤ 10*r i ∨ leaves ≤ 2^r i) →
        Rate (fun z => Success (language i N) f K (roll i N B z))
          (Real.exp (-(r i/4:ℝ))) := by
  obtain ⟨a,b⟩ := Cubic.index_spec big
  refine ⟨dimension a,?_,exact_cnf,width _ _,occurrences,size a,fun B len =>
    ⟨length_bits a B,short a B len,padded a len⟩⟩
  rw [←Cubic.card] at b
  have he := (ratio (Cubic.index N)).2
  unfold length at he
  omega
#print axioms generate_eq
#print axioms main
end
end Astra.Finite.Fixed
