import BitWriter
import CompletePins
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

open Astra Astra.Finite
noncomputable section
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 16000
variable {α : Type} {n b : α → ℕ} {X : α → Type} [∀ x,Fintype (X x)] [∀ x,Radix (X x)]

/-- One finite binary program, fixed before the input and random tape.
    The positions are serialized by increasing radix index. -/
def Generates (n b : α → ℕ) (X : α → Type) [∀ x,Fintype (X x)]
    (ok : Toss X → (ℕ → ℤ) → Prop) : Prop :=
  ∃ (s : Sampler) (P : ℕ → ℕ), Poly P ∧ ∀ x : Toss X, ∃ f : ℕ → ℤ,
    SampleRun s (marks (n x.1)) (marks (b x.1))
      (pad (bitsFor (X x.1)) x.2.val) (stream f (n x.1)) (P (n x.1+b x.1)) ∧
    parseMany (n x.1) (stream f (n x.1)) = ((List.range (n x.1)).map f,[]) ∧
    ok x f

theorem generate (ticket : Tickets (pair n b) X) (w : Writer)
    (len : ∀ x : Toss X, w.len.run [x.2.val,n x.1,b x.1] = n x.1)
    (work : ∃ p, Poly p ∧ ∀ x : Toss X, w.cost [x.2.val,n x.1,b x.1] ≤ p (n x.1+b x.1))
    (ok : Toss X → (ℕ → ℤ) → Prop)
    (result : ∀ x, ok x (w.run [x.2.val,n x.1,b x.1])) : Generates n b X ok := by
  obtain ⟨p,hp,u⟩ := work
  obtain ⟨q,hq,v⟩ := ticket.count.bits
  obtain ⟨c,e,⟨r,hr,t⟩,_⟩ := ticket.bits
  let z := fun a => a+1+p a+q a+r a
  have hz : Poly z := (((Poly.var.sum (.num 1)).sum hp).sum hq).sum hr
  refine ⟨⟨c,w⟩,_,budgetPoly hz,fun x => ⟨_,?_,stream_ok ..,result x⟩⟩
  let y := n x.1+b x.1
  have k : bitsFor (X x.1) ≤ q y := v x.1
  have d : c.time [n x.1,b x.1] ≤ r y := t x.1
  have g : w.cost [x.2.val,n x.1,b x.1] ≤ p y := u x
  have f := sample_ok ⟨c,w⟩ (n x.1) (b x.1) (bitsFor (X x.1)) x.2.val (z y)
    (e x.1) x.2.isLt (by unfold z y; omega) (by unfold z y; omega)
    (by unfold z; omega) (d.trans (by unfold z; omega)) (g.trans (by unfold z; omega))
  simp only [len] at f
  exact f

theorem localBits : Generates TableJob.n TableJob.b sims (fun x f => ∀ j : points x,
    (f (Radix.key _ j) : ℝ) = Fixed.roll (Cubic.index x.1.n) x.1.n x.1.b x.2 j) := by
  obtain ⟨w,l,h,t⟩ := localLaw
  exact generate localTickets w l t _ h

theorem tableBits : Generates TableJob.n TableJob.b trials (fun x f =>
    ∀ (h : x.1.n ≤ x.1.b) (j : cells x),
      f (Radix.key _ j) = Cubic.generate (Cubic.index_spec x.1.large).1 h x.2 j ∧
      (f (Radix.key _ j) : ℝ) = Cubic.draw (Cubic.index_spec x.1.large).1 h x.2 j) := by
  obtain ⟨w,l,h,t⟩ := tableLaw
  exact generate tableTickets w l t _ h

theorem satBits : Generates SatJob.n SatJob.b seeds (fun x f =>
    ∀ (h : x.1.n ≤ x.1.b) (j : locations x),
      f j.val = Packed.generate x.1.fits x.1.room h x.2 j ∧
      (f j.val : ℝ) = Packed.draw x.1.fits x.1.room h x.2 j) := by
  obtain ⟨w,l,h,t⟩ := satLaw
  exact generate satTickets w l t _ h
#print axioms localBits
#print axioms tableBits
#print axioms satBits
end
end PriceTime.Binary
