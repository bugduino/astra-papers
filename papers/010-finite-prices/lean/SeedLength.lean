import SeedBits
import HeaderBits
namespace Astra.Finite
noncomputable section
set_option synthInstance.maxSize 4096
open Classical Finset
variable {i l N C o B : ℕ}

lemma seed_card' {I D : Type} [Fintype I] [Fintype D] {d : ℕ}
    (hi : Fintype.card I ≤ N) (hd : d ≤ N) (hr : Fintype.card D ≤ N)
    (B : ℕ) [a : Fintype (Sample I D (grid B) d)] :
    Fintype.card (Sample I D (grid B) d) ≤ 2^seedBound N B := by
  convert seed_card hi hd hr B using 2

namespace Cubic
theorem bits (fit : 4096*M i ≤ N) (B : ℕ) :
    bitsFor (Trials i N B) ≤ 2048*N + seedBound N ((B+2)*(2*N+1))+1 := by
  have sm : M i ≤ N := by omega
  have he : Fintype.card (I i) ≤ N := by rw [Fintype.card_fin]; exact sm
  haveI := seeds (I i) (D i) (depthCap (J i N) B) (steps i)
  apply seed_log
  rw [Fintype.card_prod,pow_add]
  have hl : steps i ≤ M i := by unfold steps M; omega
  have hu : depthCap (J i N) B = (B+2)*(2*N+1) := by rw [depthCap,(full fit).1]
  rw [←hu]
  exact Nat.mul_le_mul ((header i).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (seed_card' he (hl.trans sm) ((rows i).trans sm) _)
end Cubic

namespace Packed
theorem bits (hi : Fits C l i) (ho : Fixed.factor l * Fixed.dist o ≤ l) (B : ℕ) :
    bitsFor (Seeds i o l B) ≤
      headerBound (5*l+1) + (seedBound (5*l+1) (cap l B) + seedBound (5*l+1) (cap l B))+1 := by
  have sm : M i ≤ 5*l+1 := by have := hi.2.2.1; omega
  have small := (Fixed.budget ho).1
  haveI := live hi.1
  haveI := seeds (I i) (Rows i) (cap l B) (steps i)
  haveI := seeds (Fixed.Bits o) (Fixed.Labels o) (cap l B) (Fixed.d o)
  apply seed_log
  rw [Fintype.card_prod,pow_add]
  apply Nat.mul_le_mul (header hi.1 sm)
  rw [Fintype.card_prod,pow_add]
  have he : Fintype.card (I i) ≤ 5*l+1 := by rw [Fintype.card_fin]; exact sm
  have hl : Fintype.card (Fixed.Labels o) ≤ 5*l+1 := by
    rw [Fixed.number]; unfold Fixed.M at small; omega
  have ha : Fintype.card (Fixed.Bits o) ≤ 5*l+1 := by
    rw [Fixed.whole]; unfold Fixed.M at small; omega
  exact Nat.mul_le_mul (seed_card' he (show steps i ≤ 5*l+1 by unfold steps; omega)
    ((rows hi.1).trans sm) _) (seed_card' ha ((Fixed.step_bound o).trans
      (small.trans (by omega))) hl _)
end Packed
#print axioms Cubic.bits
#print axioms Packed.bits
end
end Astra.Finite
