import Reader
namespace Astra
noncomputable section
open Classical Finset
variable {N L : ℕ} {s : Layout}
namespace Sweep

def core (f : s.Fits L) (x : s.Pos → Bool) (b : s.fields L → Bool) :=
  let p := Layout.packet f
  let H := (p.get b).1
  bind (reports s H x) (fun v => allAt (fun i => one (b i = p.put (H,v) i)))

lemma core_out (f : s.Fits L) (x : s.Pos → Bool) (b : s.fields L → Bool) :
    (core f x b).out = (b = (Layout.packet f).put
      (((Layout.packet f).get b).1,s.scan ((Layout.packet f).get b).1 x)) := by
  simp only [core,bind,reports_out,allAt,map,collect,one,Layout.scan_eq]
  exact propext (Iff.symm funext_iff)

lemma core_cost (f : s.Fits L) (h : s.length L ≤ N) (hs : s.scans ≤ 10*N^5)
    (x : s.Pos → Bool) (b : s.fields L → Bool) : (core f x b).ticks ≤ 20*N^5 + N := by
  simp only [core,bind,allAt,map,collect,one,sum_const,card_univ,Layout.fields,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,mul_one]
  have hw := reports_ticks ((Layout.packet f).get b).1 x
  unfold Layout.length at h
  omega
end Sweep

namespace Study
open Sweep
def runTest (z : Bits N) : Sweep Prop :=
  if h : Scales.threshold ≤ N then
    Sweep.map (fun v => v.1 ∧ v.2) (pair
      (core (Scales.fits h) (z ∘ Layout.tableIx (Scales.room h))
        (z ∘ Layout.fieldIx (Scales.room h)))
      (Sweep.tail (z ∘ Layout.tailIx (Scales.room h))))
  else Sweep.tail z

theorem uniform_test (z : Bits N) :
    ((runTest z).out ↔ word z ∈ words N) ∧ (runTest z).ticks ≤ 1+6*N+12*N^2+20*N^5 := by
  rw [membership,runTest,test]
  split
  next h =>
    simp only [Sweep.map,pair,core_out,tail_out,iff_self,true_and]
    have hc := core_cost (Scales.fits h) (Scales.room h) (Scales.work h)
      (z ∘ Layout.tableIx (Scales.room h)) (z ∘ Layout.fieldIx (Scales.room h))
    have ht := tail_cost (z ∘ Layout.tailIx (Scales.room h))
    have hp := Nat.sub_le N ((Scales.layout h).length (Scales.chosen N))
    have hs := Nat.pow_le_pow_left hp 2
    omega
  next =>
    exact ⟨by rw [tail_out],(tail_cost z).trans (by omega)⟩

#print axioms uniform_test
end Study
end
end Astra
