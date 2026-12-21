import BitLaws
import TableTest
namespace PriceTime.Binary
open Finset
set_option maxHeartbeats 480000
set_option maxRecDepth 4096

open Astra Astra.Finite
noncomputable section
set_option synthInstance.maxSize 8192
set_option exponentiation.threshold 16000
open Classical
variable {α : Type} {n : α → ℕ} {I : α → Type} [∀ x,Radix (I x)] {v : ∀ x,I x → Bool}

/-- Count the input bits on the first pass, then load the padded word
    on the second pass. No separate length or construction index is given. -/
def DecideRun (c : Code) (x out : Word) (time : ℕ) :=
  ∃ N u t k,
    (countBits x).ticks ≤ (N+1)*(N+4) ∧ Take N (countBits x).out x u t ∧
    Exec N c [(countBits x).out,u] out k ∧ slotCost N*(t+k+1) ≤ time
def Decides (n : α → ℕ) {I : α → Type} [∀ x,Radix (I x)]
    (v : ∀ x,I x → Bool) (P : α → Prop) : Prop :=
  ∃ c p, Poly p ∧ ∀ x, DecideRun c (pad (n x) (Radix.key _ (v x)))
    (if P x then [true] else []) (p (n x))

theorem testBits {P : α → Prop} (d : ∀ x,Radix.size (I x) = n x)
    (h : Test (wordCtx n I v) P) : Decides n v P := by
  obtain ⟨c,r,⟨p,hp,u⟩,_⟩ := h
  let z := fun a => a+1+p a
  refine ⟨c,_,budgetPoly ((Poly.var.sum (.num 1)).sum hp),?_⟩
  intro x
  let k := n x
  let a := Radix.key _ (v x)
  have f : a < 2^k := by
    have q : a < Radix.size (I x → Bool) := (Radix.code (v x)).isLt
    rwa [arrSize,boolSize,d] at q
  have b : k+1 ≤ z k := Nat.le_add_right ..
  have g : c.time [k,a] ≤ p k := u x
  have m : Room (z k) (words [k,a]) :=
    ((roomNil _).cons ((width_le f.le).trans b)).cons (roomParse b)
  obtain ⟨t,s,w⟩ := simulate c (z k) [k,a] m (g.trans (Nat.le_add_left ..))
  have ok : encode (c.run [k,a]) = if P x then [true] else [] := by
    change encode (c.run ((wordCtx n I v).args x)) = _
    rw [r]; split <;> simp_all
  rw [ok] at s
  refine ⟨z k,encode a,k+1,t,?_,?_,?_,Nat.mul_le_mul_left _ (by change _ ≤ 8*(k+1+p k+1); omega)⟩
  · have l := count_cost (pad k a)
    rw [pad_length] at l
    exact l.trans (Nat.mul_le_mul (by omega) (by omega))
  · rw [count_ok,pad_length]; exact fairInput b f
  · rw [count_ok,pad_length]; exact s

theorem flagBits : Decides FlagJob.n FlagJob.w (fun x => word x.w ∈ CNF.flagged x.l) :=
  testBits (fun _ => rfl) flagMember
theorem localTestBits : Decides WordJob.n WordJob.word (fun x => Fixed.formula x.word) :=
  testBits (fun x => (rsize _).trans (Fixed.dimension (Cubic.index_spec x.big).1)) localTest
theorem tableTestBits : Decides tableLength (I:=tableFamily) (fun x => x.2)
    (fun x => word x.2 ∈ (Cubic.canonical (Cubic.index x.1.val)).family (Cubic.index_spec x.1.property).1) :=
  testBits (fun x => (rsize _).trans (Cubic.full (Cubic.index_spec x.1.property).1).1) tableMember
#print axioms tableTestBits
#print axioms flagBits
#print axioms localTestBits
end
end PriceTime.Binary
