import PairHashes
import LocalStream

/-! Global and local hash generators. The latter must work for any
group load up to k, including zero and all light groups. -/
namespace Hazard.Machine
open Cell Build Tables Hash

variable {I J : Type} {t : Task I} {s : Task J} {m n k l w : I → ℕ}

open Packing Costed.ScheduleRows

theorem exp_bound (d : ℕ) : Fits compiler (fun x => 2^(d*x.k)) :=
  (liftSmall (twoK.power d)).mono fun x => by
    change 2^(d*x.k) ≤ (2^x.k)^d
    rw [← pow_mul,mul_comm d]

def mainList (x : Case) := (hashes x.n x.k x.pos x.le).val

theorem hashes_program : Runs compiler (fun x => maps (mainList x)) := by
  have large (x : Case) : 1 < 2*x.n := by have := x.pos;have := x.le;omega
  have L := (((Count.const 2).times countN).depth large).succ
  have H := family_maps L countK countN (fun _ => Nat.succ_pos _) Case.pos
    (fun x => (show x.n ≤ 2*x.n by omega).trans (Tables.interval (large x)).2)
    (exp_bound 32)
  exact H

theorem local_maps_program {b : I → ℕ} (N : Count t n)
    (sz : ∀ i, n i ≤ 2^2^b i) (B : Count t b)
    (limit : Fits t (fun i => 2^b i)) (W : Count t w) (exp : Fits t (fun i => 2^(32*w i))) :
    Runs t (fun i => maps (lists (sz i) (w i))) := by
  apply Runs.casesOnBit (W.le B)
  · intro J r a light
    have H := Runs.buildArray (fun i (_ : Fin (n (a i))) => num 0) (N.pull a)
      (fun _ _ _ => Runs.literal (num 0))
    exact (H.both Runs.empty).cast fun j => by
      simp only [lists,dif_pos (of_decide_eq_true (light j))]
      rfl
  · intro J r a heavy
    have L := ((Count.const 2).pow B (fun _ => by decide) limit).pull a
    have wp (i : J) : 0 < w (a i) := by
      have h : ¬ w (a i) ≤ b (a i) := of_decide_eq_false (heavy i)
      omega
    apply (family_maps L (W.pull a) (N.pull a) (fun _ => Nat.pow_pos (by decide)) wp
      (fun i => sz (a i)) (exp.pull a)).cast
    intro i
    simp only [lists,dif_neg (of_decide_eq_false (heavy i)),maps,series,List.map_map]
    apply congrArg line
    apply List.map_congr_left
    intro g _
    rfl

#print axioms hashes_program
#print axioms local_maps_program

end Hazard.Machine
