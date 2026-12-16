import PairAssembly

/-! A common polynomial scale in 2^k and n+s+1 for the whole writer.
The schedule and palette are separate hypotheses at this point. -/
namespace Hazard.Machine
open Cell Build Emit Build.Direct Hazard.Fast Recolor Packing

structure Case where
  n : ℕ
  k : ℕ
  pos : 1 ≤ k
  le : k ≤ n
  src : Bank n
  ok : valid src
  nonempty : src ≠ []

def Case.param (x : Case) : Packing.Input := ⟨x.n,x.k,x.src.length,x.pos,x.le⟩
def Case.scale (x : Case) := 2^x.k * (x.n+x.src.length+1)
def Case.input (x : Case) := Cell.pair (num x.n) (Cell.pair (num x.k) (tape x.src))

theorem Case.large (x : Case) : x.param.base ≤ x.scale :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_add_right _ _) _)

def compiler : Task Case := ⟨Case.input,Case.scale,fun x => (base_two x.param).trans x.large⟩

theorem liftSmall {f : Packing.Input → ℕ} (h : Small f) :
    Fits compiler (fun x => f x.param) := by
  obtain ⟨c,H⟩ := packed h
  exact ⟨c,fun x => (H x.param).trans (Nat.pow_le_pow_left x.large c)⟩

theorem countN : Count compiler Case.n := ⟨Runs.input.fst,liftSmall smallN⟩
theorem countK : Count compiler Case.k := ⟨Runs.input.snd.fst,liftSmall smallK⟩

theorem sourceOK : Source compiler Case.src := by
  refine ⟨Runs.input.snd.snd,Fits.base.mono ?_,Case.ok⟩
  intro x
  exact (show x.src.length ≤ x.n+x.src.length+1 by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

def Case.width (x : Case) := Packing.width x.n

abbrev Schedules := ∀ x : Case, Schedule x.n x.k x.width

structure Sched (sc : Schedules) : Prop where
  valid : ∀ x, (sc x).Valid
  small : ∀ x, (sc x).Small
  routes : Routes compiler sc

structure Palette (C U V : Case → Type) [∀ i, DecidableEq (C i)]
    (p : ∀ x : Case, Plan (Fin x.n) (C x) (U x) (V x)) (cs : ∀ i, List (C i))
    (e : ∀ i, C i → Cell) (u : ∀ i, U i → Cell) (v : ∀ i, V i → Cell) : Prop where
  sound : ∀ x, (p x).Sound x.width
  small : ∀ x, (p x).Small x.width
  size : ∀ x, (cs x).length ≤ 2^(37*(x.width+1))
  full : ∀ x c, c ∈ cs x
  read : Runs compiler (fun i => series (e i) (cs i))
  eq : Checks compiler e
  menu : Menu compiler p e u v

variable {sc : Schedules} {C U V : Case → Type} [∀ i, DecidableEq (C i)]
    {p : ∀ x : Case, Plan (Fin x.n) (C x) (U x) (V x)} {cs : ∀ i, List (C i)}
    {e : ∀ i, C i → Cell} {u : ∀ i, U i → Cell} {v : ∀ i, V i → Cell}

theorem generate (r : Sched sc) (h : Palette C U V p cs e u v) :
    Writes compiler (fun x => Direct.assemble (sc x) (p x) (cs x) x.src) := by
  have B := countK.blocks countN.width (fun _ => Nat.succ_pos _)
  have L := (liftSmall (Costed.width_exp 37)).mono (g:=fun x => (cs x).length) h.size
  have H (x : Case) : 0 < (cs x).length := List.length_pos_of_mem (h.full x (p x).start)
  apply r.routes.assemble h.menu countN countK B sourceOK h.eq h.read L H
  · exact (liftSmall state_size).mono fun x => Nat.pow_le_pow_left (h.size x) _
  · apply (liftSmall (twoK.power 2)).mono
    intro x
    change 2^(2*x.k) ≤ (2^x.k)^2
    rw [← pow_mul,mul_comm 2]

#print axioms generate

end Hazard.Machine
