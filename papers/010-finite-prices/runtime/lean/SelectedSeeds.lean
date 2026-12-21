import UniformTickets
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

lemma satLengths : ∃ L₀, ∀ L ≥ L₀, ∀ B, ∃ x : SatJob, x.n = 5*L+1 ∧ x.b = B := by
  obtain ⟨L₀,h⟩ := Packed.main (sub_lt_self Bank.alpha zero_lt_one)
    (sub_lt_self Packed.beta zero_lt_one)
  refine ⟨L₀,fun L hL B => ?_⟩
  obtain ⟨hi,ho,_⟩ := h L hL
  exact ⟨⟨L,B,hi,ho⟩,rfl,rfl⟩

lemma tableLive (x : TableJob) : Nonempty (trials x) := by
  let i := Cubic.index x.n
  have t := Astra.Finite.seeds (Cubic.I i) (Cubic.D i) (depthCap (Cubic.J i x.n) x.b) (Cubic.steps i)
  exact ⟨Classical.choice (Cubic.inhabitedX i),Classical.choice t⟩

lemma satLive (x : SatJob) : Nonempty (seeds x) := by
  let i := Packed.index Packed.constant x.l
  let o := Fixed.index x.l
  have t := Astra.Finite.seeds (Packed.I i) (Packed.Rows i) (Packed.cap x.l x.b) (Packed.steps i)
  have f := Astra.Finite.seeds (Fixed.Bits o) (Fixed.Labels o) (Packed.cap x.l x.b) (Fixed.d o)
  exact ⟨Classical.choice (Packed.live x.fits.1),Classical.choice t,Classical.choice f⟩

def tableSample (z : Toss trials) := decode (tableLive z.1)
  (Radix.cubicOrder (Cubic.index z.1.n) z.1.n z.1.b) z.2
def satSample (z : Toss seeds) := decode (satLive z.1)
  (Radix.packedOrder (Packed.index Packed.constant z.1.l) (Fixed.index z.1.l) z.1.l z.1.b) z.2

theorem tableKey : Fast (coins tableIn trials) (fun z => Radix.key _ (tableSample z)) :=
  tableTickets.read tableLive
theorem satKey : Fast (coins satIn seeds) (fun z => Radix.key _ (satSample z)) :=
  satTickets.read satLive

#print axioms tableKey
#print axioms satKey
#print axioms satLengths
end
end PriceTime
