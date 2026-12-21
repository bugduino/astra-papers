import CardClock
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 270000
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

def fCount (i t : ℕ) := rawCount (Fixed.M i) (Fintype.card (Fixed.Labels i)) t (Fixed.d i)
def cCount (i N B : ℕ) := Fintype.card (Cubic.X i) *
  rawCount (Cubic.M i) (Fintype.card (Cubic.D i)) (tw N B) (Cubic.steps i)
def pCount (i o L B : ℕ) := Fintype.card (Packed.X i) *
  (rawCount (Packed.M i) (Fintype.card (Packed.Rows i)) (tw (5*L+1) B) (Packed.steps i) *
    fCount o (tw (5*L+1) B))

lemma fLaw (i N B : ℕ) (h : Fixed.fit i N) :
    Fintype.card (Fixed.Sims i N B) = fCount i (tw N B) := by
  unfold Fixed.Sims grid depthCap
  rw [Fixed.dimension h,rawLaw,Fixed.whole]
  rfl
lemma cLaw (i N B : ℕ) (h : 4096 * Cubic.M i ≤ N) :
    Fintype.card (Cubic.Trials i N B) = cCount i N B := by
  unfold Cubic.Trials Draws grid depthCap
  rw [Fintype.card_prod,(Cubic.full h).1,rawLaw,Fintype.card_fin]
  rfl
lemma pLaw (i o L B : ℕ) :
    Fintype.card (Packed.Seeds i o L B) = pCount i o L B := by
  unfold Packed.Seeds
  rw [Fintype.card_prod]
  unfold pCount
  apply congrArg (fun y => Fintype.card (Packed.X i) * y)
  unfold Packed.Left Packed.Right grid Packed.cap depthCap Packed.Site
  rw [Fintype.card_prod,Fintype.card_fin,rawLaw,rawLaw,Fintype.card_fin,Fixed.whole]
  rfl

#print axioms fLaw
#print axioms cLaw
#print axioms pLaw
end
end PriceTime
