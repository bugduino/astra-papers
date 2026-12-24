import Detect533
import Whole536
import Recover540
import Grouped534
import TwoHeights
import CodeGroup
import CodePrefix
noncomputable section
namespace Candidate

/-- This records the simultaneous array conclusions of the two proposed
geometric estimates. These estimates themselves still require proofs.
The arbitrary joint contraction in 534 has a separate geometric input. -/
theorem array_consequences (x : Box.ExactMoving) (y : Box.ExactPerSplit) :
    Goal532Uniform ∧ Goal532 ∧ Goal535 ∧ Goal536Array ∧ Goal539 ∧ Goal540Poly ∧
    Goal540Common ∧ Absolute551 ∧ Goal551 ∧ Goal552 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := Box.combined x y
  exact ⟨a,b,c,errors_of_535 c,d,e,common_of_539 d,f,g,h⟩

end Candidate
