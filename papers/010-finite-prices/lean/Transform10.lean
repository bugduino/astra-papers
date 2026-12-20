import Linear10
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}
variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}
open Cert
variable {w : ℕ} {a b : X → ℤ}

open Finite
variable {d r : ℕ}

def vec (w : ℕ) (u : J → X → ℤ) (x : X) (p : J × Fin w) := digits w (u p.1) x p.2
abbrev Vec (f : X → BitVec I) (w : ℕ) (u : J → X → ℤ) (n : ℕ) :=
  Block f (vec w u) n

variable [Fintype J] [Fintype K] [Radix J] [Radix K]
def transformBy (w : ℕ) (a : K → J → ℤ)
    (hj : Fintype.card J ≤ r) (hk : Fintype.card K ≤ r) :
    (d : ℕ) → (f : (Fin d → J) → X → ℤ) →
    Vec (vec w f) w (transform a f) (d*r^d*stepCost r w)
  | 0,f => by
    let h := Block.select (fun p : (Fin 0 → K) × Fin w => ((Fin.elim0 : Fin 0 → J),p.2)) (vec w f)
    refine (h.weaken (Nat.zero_le _)).same (fun _ => rfl) ?_
    intro x; funext i
    have hh : transform a f i.1 x = f Fin.elim0 x := by
      simp [transform,ten]; congr
    exact congrArg (digitAt i.2.val) hh.symm
  | d+1,f => by
    let s (j : J) (z : Fin d → J) := f (Fin.cons j z)
    let g (j : J) := transform a (s j)
    let h (j : J) := (transformBy w a hj hk d (s j)).inputs (vec w f)
      (fun p => (Fin.cons j p.1,p.2)) (fun _ => rfl)
    let b := Block.batch (Radix.enum J) h
    let input (x : X) (p : J × (Fin d → K) × Fin w) := vec w (g p.1) x p.2
    let last (y : Fin (d+1) → K) : Num input w (transform a f y) (stepCost r w) := by
      let tail := fun i : Fin d => y i.succ
      let c := weighted input w (fun j => g j tail) (a (y 0))
        (fun j i => (j,tail,i)) (fun _ _ => rfl)
      refine (c.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right (work w) hj) w)).same
        (fun _ => rfl) ?_
      intro x; funext i
      exact congrArg (digitAt i.val) (ten_succ a f y x).symm
    refine (b.next (Block.batch (Radix.enum _) last)).weaken ?_
    rw [Fintype.card_fun,Fintype.card_fin]
    calc
      _ ≤ r*(d*r^d*stepCost r w) + r^(d+1)*stepCost r w :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hj) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _))
      _ = _ := by ring

variable {A : Type} [Fintype A] [Radix A]
def sandwich (w : ℕ) (a : A → J → ℤ) (b : K → A → ℤ)
    (q : (Fin d → A) → ℤ) (f : (Fin d → J) → X → ℤ)
    (hj : Fintype.card J ≤ r) (ha : Fintype.card A ≤ r) (hk : Fintype.card K ≤ r) (hr : 0 < r) :
    Vec (vec w f) w (sandwichMap a b q f) (tensorCost d r w) := by
  let y := transform a f
  let z := fun i x => q i * y i x
  let c (i : Fin d → A) : Num (vec w y) w (z i) (stepCost r w) := by
    refine ((mulBy (y i) w (q i)).inputs (vec w y) (fun j => (i,j)) (fun _ => rfl)).weaken ?_
    exact le_trans (b:=work w) (by unfold work; omega)
      ((Nat.le_mul_of_pos_left _ hr).trans (Nat.le_add_left _ _))
  refine (((transformBy w a hj ha d f).next (Block.batch (Radix.enum _) c)).next
    (transformBy w b ha hk d z)).weaken ?_
  rw [Fintype.card_fun,Fintype.card_fin]
  unfold tensorCost
  calc
    _ ≤ d*r^d*stepCost r w + r^d*stepCost r w + d*r^d*stepCost r w := by gcongr
    _ = _ := by ring
#print axioms sandwich
end
end Astra.Build
