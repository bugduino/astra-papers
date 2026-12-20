import LexLower
namespace Astra.Finite
noncomputable section
open Classical Finset
set_option synthInstance.maxSize 8192
variable {i l N k : ℕ}

namespace Cubic
theorem comparisons (cfg : Setup i) (fit : 4096*M i ≤ N)
    {f : Fn (J i N)} {V' : Set (Fn (J i N))}
    (c : Signed (J i N) k V') (out : f ∈ V') (hs : Supports (cfg.family fit) f) :
    E i*r i < k := by
  obtain ⟨x,hx⟩ := falls (many i) (cfg.exceptions.grow (by gcongr; norm_num))
  have ok := of_not_not hx
  exact FiberMap.lower (cfg.data x) (cfg.ports fit x) ok.1 ok.2
    (by have := many i; omega) (limits i) (tagged_binary cfg.data cfg.tag (extra fit)) hs c out
#print axioms comparisons
end Cubic

namespace Packed
open Bank
theorem comparisons (fit : Fits constant l i)
    {f : Fn (Site l)} {V' : Set (Fn (Site l))}
    (c : Signed (Site l) k V') (out : f ∈ V') (hs : Supports (CNF.flagged l) f) :
    n i*r i < k := by
  let cfg := canonical fit.1
  haveI := live fit.1
  obtain ⟨x,hx⟩ := falls (high i) (cfg.exceptions.grow (by gcongr; norm_num))
  have ok := of_not_not hx
  obtain ⟨b⟩ := cfg.faces fixed fit.2.1 (by have := fit.2.2.1; omega)
    (by have := fit.2.2.2; omega) x
  have he := limits fit.1
  exact FiberMap.lower (cfg.data x) b ok.1 ok.2
    (by have := high i; have := he.main; omega) he (CNF.binary_flagged l) hs c out
#print axioms comparisons
end Packed
end
end Astra.Finite
