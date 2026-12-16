import SweepStack

/-! Compile each finite stack processor to a single binary tape.
The initial tape here is the encoded column table. It has not yet
been initialized from the unary length, instance and random bits. -/
namespace Study003.Sweep
open Blocks

def flatten {k : ℕ} (hk : 0 < k) (t : ℤ → Letter k) : Bits := fun i =>
  t (i / (k:ℤ)) ⟨(i % (k:ℤ)).toNat,by
    have := Int.emod_lt_of_pos i (by omega : (0:ℤ) < k)
    omega⟩

theorem packed {k : ℕ} (hk : 0 < k) (t : ℤ → Letter k) :
    pack k (flatten hk t) = t := by
  funext i j
  have H : (j.val : ℤ) < k := by omega
  unfold pack flatten
  simp only [add_comm (i*(k:ℤ)),Int.add_mul_ediv_right _ _ (by omega : (k:ℤ) ≠ 0),
    Int.ediv_eq_zero_of_lt (by omega) H,zero_add,Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by omega) H,Int.toNat_natCast]

theorem blank {k : ℕ} (hk : 0 < k) (t : ℤ → Letter k)
    (i : ℤ) (h : t (i / (k:ℤ)) = fun _ => false) :
    flatten hk t i = false := by simp [flatten,h]

namespace Processor

variable {Q I : Type} (p : Processor Q I)

abbrev Stage (Q I : Type) := Phase Q (I → Edit I) (Column I)

variable [Fintype I] [DecidableEq I]

abbrev width (I : Type) [Fintype I] [DecidableEq I] := Fintype.card (Cell (Column I))

theorem positive : 0 < width I := by
  letI : Nonempty (Cell (Column I)) := ⟨.boundary⟩
  exact Fintype.card_pos

noncomputable def code (I : Type) [Fintype I] [DecidableEq I] :
    Alphabet (Cell (Column I)) (width I) := letters .boundary

noncomputable def setup (s : Q × Stacks I) (h : ℕ) :=
  flatten positive (p.sweep.showRow (code I) (table s h)).tape

def cost (I : Type) [Fintype I] [DecidableEq I] (h t : ℕ) :=
  Local.duration h t * period (width I)

theorem cost_poly (I : Type) [Fintype I] [DecidableEq I] {h t : ℕ → ℕ}
    (hh : Tape.Poly h) (ht : Tape.Poly t) : Tape.Poly (fun n => cost I (h n) (t n)) :=
  (Local.clock hh ht).mul (.const _)

variable [Fintype Q]

/-- One machine, independent of start contents, height and clock. -/
theorem compile :
    ∃ (n : ℕ) (b : Tape.Machine n), ∀ (x : Stacks I) (h t : ℕ), Fits x h →
      let v : Tape.Config n := ⟨b.start,p.setup (p.initial,x) h⟩
      ((Tape.tick b)^[cost I h t] v).state = b.accept ↔
        (p.tick^[t] (p.initial,x)).1 = p.accept := by
  classical
  let e := Fintype.equivFin (State (Stage Q I) (width I))
  let m := p.sweep.machine (code I)
  let b := binary m e
  refine ⟨_,b,fun x h t hx => ?_⟩
  let s := (p.initial,x)
  let v : Tape.Config _ := ⟨b.start,p.setup s h⟩
  have hand : Matches e v (p.sweep.showRow (code I) (table s h)) := ⟨rfl,packed positive (p.sweep.showRow (code I) (table s h)).tape⟩
  have H := simulate_many m e _ _ hand (Local.duration h t)
  unfold m at H
  rw [simulate _ _ rfl s h t hx] at H
  change ((Tape.tick b)^[cost I h t] v).state = b.accept ↔ _
  refine (iff_of_eq (congrArg (· = b.accept) H.1)).trans ?_
  change e (ready (width I) (.start (p.tick^[t] s).1)) = e (ready (width I) (.start p.accept)) ↔ _
  rw [e.apply_eq_iff_eq]
  simp [ready,s]

#print axioms compile

end Processor

end Study003.Sweep
