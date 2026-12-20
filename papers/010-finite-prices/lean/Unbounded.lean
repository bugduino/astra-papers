import PricePrograms
namespace Astra.Finite
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
variable {Y : Type} {k i o l N : ℕ}

theorem finite_size {A : Set (Fn Y)} (h : Positive Y k A) : ∃ n, Shared Y n k A := by
  induction h with
  | start => exact ⟨_,.start⟩
  | var _ j h => obtain ⟨_,p⟩ := h; exact ⟨_,p.var j⟩
  | const _ hc h => obtain ⟨_,p⟩ := h; exact ⟨_,p.const hc⟩
  | mul _ u v h => obtain ⟨_,p⟩ := h; exact ⟨_,p.mul u v⟩
  | div _ u v h => obtain ⟨_,p⟩ := h; exact ⟨_,p.div u v⟩
  | add _ u v h => obtain ⟨_,p⟩ := h; exact ⟨_,p.add u v⟩

namespace Cubic
theorem unlimited (fit : 4096*M i ≤ N)
    {f : Fn (J i N)} {A : Set (Fn (J i N))}
    (c : Positive (J i N) k A) (out : f ∈ A)
    (good : ∃ K, Approximates ((canonical i).family fit) K f) : E i*r i < k := by
  obtain ⟨_,p⟩ := finite_size c
  exact (canonical i).all_prices fit p out good
#print axioms unlimited
end Cubic

namespace Packed
open Bank
theorem unlimited (hi : Fits constant l i) (ho : Fixed.factor l * Fixed.dist o ≤ l)
    {f : Fn (Site l)} {a : Set (Fn (Site l))}
    (c : Positive (Site l) k a) (out : f ∈ a)
    (good : ∃ K, Approximates (CNF.flagged l) K f) : n i*r i < k := by
  obtain ⟨_,p⟩ := finite_size c
  exact all_prices (canonical hi.1) hi ho ((canonical hi.1).makePair fixed hi ho) p out good
#print axioms unlimited
end Packed
end
end Astra.Finite
