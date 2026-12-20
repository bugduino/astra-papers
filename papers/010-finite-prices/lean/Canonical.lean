import MakePair
namespace Astra.Finite
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
variable {i o C B l N : ℕ}

namespace Cubic
def draw (fit : 4096*M i ≤ N) (len : N ≤ B) :=
  (canonical i).price fit B ∘ decode ((canonical i).result fit len).live (Radix.cubicOrder i N B)

theorem main (big : 4096*M 0 ≤ N) :
    let i := index N
    let fit := (index_spec big).1
    Fintype.card (J i N) = N ∧
    N ≤ 2^336*r i ∧ N^4 ≤ (2^660*(Nat.log 2 N)^2*(E i*r i))^3 ∧
    ∀ B, ∀ len : N ≤ B,
      bitsFor (Trials i N B) ≤ 2048*N + seedBound N ((B+2)*(2*N+1))+1 ∧
      (∀ x, Short N B (draw fit len x)) ∧
      ∀ K, 1 ≤ K → K ≤ tolerance B → ∀ f, Eligible f B (E i*r i) (r i) →
        Rate (fun x => Success ((canonical i).family fit) f K (draw fit len x))
          (Real.exp (-(r i/4:ℝ))) := by
  obtain ⟨a,b⟩ := index_spec big
  obtain ⟨ha,hb⟩ := power a b
  exact ⟨(full a).1,ha,hb,fun B len =>
    ⟨bits a B,(canonical _).finite a len (Radix.cubicOrder _ _ _)⟩⟩
#print axioms main
end Cubic

namespace Packed
open Bank
def constant : ℕ := Nat.find Cert.has_constant
lemma fixed : Cert.multiplier 256 ≤ (2:ℤ)^constant := Nat.find_spec Cert.has_constant

def draw (hi : Fits constant l i) (ho : Fixed.factor l * Fixed.dist o ≤ l)
    (len : 5*l+1 ≤ B) :=
  let v := (canonical hi.1).makePair fixed hi ho
  testPrice v B ∘ decode (combined v hi ho len).live (Radix.packedOrder i o l B)

theorem main {u z : ℝ} (hu : u < alpha) (hz : z < beta) :
    ∃ l₀, ∀ l ≥ l₀, let i := index constant l; let o := Fixed.index l
      ∃ (hi : Fits constant l i) (ho : Fixed.factor l * Fixed.dist o ≤ l),
      l < Fixed.factor l * (2^84*Fixed.dist o) ∧
      ((5*l+1:ℕ):ℝ)^u ≤ ((n i * r i : ℕ):ℝ) ∧
      ∀ B, ∀ len : 5*l+1 ≤ B,
      bitsFor (Seeds i o l B) ≤
        headerBound (5*l+1) + (seedBound (5*l+1) (cap l B) + seedBound (5*l+1) (cap l B))+1 ∧
      (∀ x, Short (5*l+1) B (draw hi ho len x)) ∧
      ∀ t, 1 ≤ t → t ≤ tolerance B →
      (∀ f, Eligible f B (n i*r i) (r i) →
        Rate (fun x => Success (CNF.flagged l) f t (draw hi ho len x))
          (Real.exp (-((5*l+1:ℕ):ℝ)^z))) ∧
      (∀ f a b, Rational (Site l) a b f → (a ≤ 10*Fixed.r o ∨ b ≤ 2^Fixed.r o) →
        Rate (fun x => Success (CNF.flagged l) f t (draw hi ho len x))
          (Real.exp (-(Fixed.r o/4:ℝ)))) := by
  obtain ⟨l₀,h⟩ := encoded hu hz fixed
  refine ⟨l₀,fun l hl => ?_⟩
  obtain ⟨hi,ho,ho',h1,h2,_⟩ := h l hl
  let v := (canonical hi.1).makePair fixed hi ho
  exact ⟨hi,ho,ho',h1,fun B len => ⟨bits hi ho B,
    (combined v hi ho len).finite hi ho len (Radix.packedOrder _ _ _ _) h2⟩⟩
#print axioms main
end Packed
end
end Astra.Finite
