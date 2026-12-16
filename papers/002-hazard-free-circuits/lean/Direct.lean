import Buffers
import Compare

/-!
A compiler from numbered programs to numbered programs. No traversal
of a syntax tree occurs in the executable implementation. The proof
interprets the output symbolically to connect it to the earlier bounds.
-/
namespace Hazard.Build.Direct
open Emit Public
variable {I : Type} {n k b : ℕ}

def finish (f : Gen I) : Mem I :=
  let z := f []
  let d := dist z.1 z.2
  .gate true d d :: z.1

theorem finish_ok {f : Gen I} {x : Wire I} (h : Makes [] f x) :
    valid (finish f) ∧ (finish f).length ≤ 2*x.cost+1 ∧
    ∀ w, signal (finish f) w = x.net.run w := by
  obtain ⟨p,hp⟩ := h [] trivial (keep _)
  let t := (f []).1
  let d := dist t (f []).2
  have pos : (f []).2 < t.length := hp.1
  have le : d < t.length := by unfold d dist; omega
  have ok : valid (finish f) := ⟨⟨le,le⟩,p.ok⟩
  refine ⟨ok,Nat.succ_le_succ (by simpa using p.bound),fun w => ?_⟩
  rw [signal,plays _ ok]
  change ternary true ((nodeAt (graph t) d).run w) ((nodeAt (graph t) d).run w) = _
  rw [show nodeAt (graph t) d = x.net from hp.2]
  cases x.net.run w with
  | none => rfl
  | some v => cases v <;> rfl

def render (sc : Schedule n k b) (kit : Kit n b) (src : Mem (Fin n)) :=
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeD
  finish (assemble sc (menu kit.data) (indices kit.data) src)

theorem render_ok (sc : Schedule n k b) (kit : Kit n b) (src : Mem (Fin n)) :
    valid (render sc kit src) ∧ (render sc kit src).length ≤ 2*(produce sc kit src).cost+1 ∧
    ∀ w, signal (render sc kit src) w = (produce sc kit src).net.run w := by
  letI := kit.field
  letI := kit.eqK
  letI := kit.eqD
  letI := kit.eqJ
  letI := kit.sizeK
  letI := kit.sizeD
  letI := kit.sizeJ
  exact finish_ok (assemble_ok sc (menu kit.data) (indices kit.data) src
    (indices_all kit.good) [])

def emit (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)) :=
  render (Tables.scheduleFor n k hk hn).val (concreteKit (Packing.enough n)) src

/-- Single deterministic compiler. The instruction bound includes both
polarities, all intermediate state buffers and the final output gate.
The overhead in this theorem is an instruction bound. -/
theorem direct :
    ∃ d : ℕ, ∀ n k : ℕ, ∀ (hk : 1 ≤ k) (hn : k ≤ n) (src : Mem (Fin n)),
      valid src → src ≠ [] →
      let dst := emit n k hk hn src
      valid dst ∧ dst.length ≤ 2^(d*k)*(n+1)^d*(src.length+1) ∧
      (∀ x : Fin n → Bool, signal dst (fun i => some (x i)) = signal src (fun i => some (x i))) ∧
      ∀ w : Word (Fin n), (stars w).card ≤ k → ∀ v : Bool,
        signal dst w = some v ↔ ∀ x, Ext w x → signal src (fun i => some (x i)) = some v := by
  obtain ⟨d,h⟩ := generated_bound
  refine ⟨d+2,fun n k hk hn src ok ne => ?_⟩
  let sc := (Tables.scheduleFor n k hk hn).val
  let kit := concreteKit (Packing.enough n)
  obtain ⟨safe,fee,_⟩ := h n k hk hn src
  obtain ⟨legal,len,run⟩ := render_ok sc kit src
  refine ⟨legal,?_,?_,?_⟩
  · let m := 2^(d*k)*(n+1)^d*(src.length+1)
    have small : (produce sc kit src).cost ≤ m := fee
    have pos : 0 < m := by unfold m; positivity
    have large : 4 ≤ 2^(2*k)*(n+1)^2 :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2*k)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have eq : 2^((d+2)*k)*(n+1)^(d+2)*(src.length+1) =
        (2^(2*k)*(n+1)^2)*m := by
      unfold m
      rw [add_mul,pow_add,pow_add]
      ring
    exact len.trans ((show 2*(produce sc kit src).cost+1 ≤ 4*m by omega).trans
      ((Nat.mul_le_mul_right _ large).trans eq.ge))
  · intro x
    rw [signal_in src ok ne]
    exact (run _).trans ((safe.2 _ (by simp) _).mpr (by
      intro y ext
      rw [show y = x from funext (fun i => ext i _ rfl)]))
  · intro w hw v
    change signal (render sc kit src) w = some v ↔ _
    rw [run]
    exact (safe.2 w hw v).trans (by simp only [signal_in src ok ne,Option.some.injEq,Ext])

/-- Copying a chain in which every gate uses its input twice. -/
def chain (m : ℕ) := finish (replicateNet (Compare.doubled () m) input)

#guard (chain 100).length == 204
#guard signal (chain 100) (fun _ => some true) == some true
#guard signal (chain 100) (fun _ => some false) == some false
#guard signal (chain 100) (fun _ => none) == none

#print axioms emit
#print axioms direct

end Hazard.Build.Direct
