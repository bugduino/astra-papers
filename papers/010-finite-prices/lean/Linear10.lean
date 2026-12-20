import Adder10
namespace Astra.Build
noncomputable section
open Classical Finset
variable {X I J K L Y : Type} {n m : ℕ}
variable {f : X → BitVec I} {g : X → BitVec J} {h : X → BitVec K}
open Cert
variable {w : ℕ} {a b : X → ℤ}

def partialScale (a : X → ℤ) (w : ℕ) :
    (d : ℕ) → (z : ℤ) → 0 ≤ z → z < 2^d →
    Num (digits w a) w (fun x => z*a x) (w + d*(2*(1+40*w)))
  | 0,z,hz,hu => by
    refine ((fixed (digits w a) w 0).weaken (by simp : w ≤ w+0*(2*(1+40*w)))).same
      (fun _ => rfl) ?_
    have h : z = 0 := by simp at hu; omega
    intro x; simp [digits,h]
  | d+1,z,hz,hu => by
    rw [pow_succ] at hu
    let h := partialScale a w d (z/2) (by omega) (by omega)
    let b := fun x => z/2*a x
    let dbl := h.next (addAt (digits w b) w b b id id (fun _ => rfl) (fun _ => rfl))
    by_cases hz' : z % 2 = 0
    · have he : (fun x => z*a x) = fun x => b x + b x := by
        funext x
        unfold b
        conv_lhs => rw [show z = z/2 + z/2 by omega,add_mul]
      refine (dbl.weaken (by nlinarith : w + d*(2*(1+40*w))+(1+40*w) ≤
        w+(d+1)*(2*(1+40*w)))).same (fun _ => rfl) ?_
      rw [he]; intro; rfl
    · have he : (fun x => z*a x) = fun x => b x + b x + a x := by
        funext x
        unfold b
        conv_lhs => rw [show z = z/2 + z/2 + 1 by omega,add_mul,add_mul,one_mul]
      let step := dbl.keep.next (addAt _ w (fun x => b x+b x) a Sum.inr Sum.inl
        (fun _ => rfl) (fun _ => rfl))
      refine (step.weaken (show w + d*(2*(1+40*w))+(1+40*w)+(1+40*w) ≤
        w+(d+1)*(2*(1+40*w)) from le_of_eq (by ring))).same (fun _ => rfl) ?_
      rw [he]; intro; rfl

def mulBy (a : X → ℤ) (w : ℕ) (z : ℤ) :
    Num (digits w a) w (fun x => z*a x) (w+w*(2*(1+40*w))) := by
  have hp : (0:ℤ) < 2^w := by positivity
  let h := partialScale a w w (z % 2^w) (Int.emod_nonneg z hp.ne') (Int.emod_lt_of_pos z hp)
  refine h.same (fun _ => rfl) ?_
  intro x; funext i; symm
  apply low_equal (w:=w) ((z/2^w)*a x) _ i.val i.isLt
  change z*a x = z % 2^w * a x + _
  calc
    _ = (z % 2^w + 2^w*(z/2^w))*a x := by rw [Int.emod_add_ediv]
    _ = _ := by ring

def sumFin (f : X → BitVec I) (w : ℕ) : (m : ℕ) → (a : Fin m → X → ℤ) → (z : Fin m → ℤ) →
    (p : Fin m → Fin w → I) → (∀ j x, f x ∘ p j = digits w (a j) x) →
    Num f w (fun x => ∑ j, z j * a j x) (w + m*work w)
  | 0,_,_,_,_ => by
    refine ((fixed f w 0).weaken (by simp : w ≤ w+0*work w)).same (fun _ => rfl) ?_
    intro x; simp [digits]
  | m+1,a,z,p,hp => by
    let first := (mulBy (a 0) w (z 0)).inputs f (p 0) (hp 0)
    let rest := sumFin f w m (fun i => a i.succ) (fun i => z i.succ)
      (fun i => p i.succ) (fun i => hp i.succ)
    refine ((together first rest).weaken (by unfold work; exact le_of_eq (by ring) :
      w+w*(2*(1+40*w))+(w+m*work w)+(1+40*w) ≤ w+(m+1)*work w)).same
      (fun _ => rfl) ?_
    intro x; simp only [digits,Fin.sum_univ_succ]

def weighted [Fintype J] [Finite.Radix J] (f : X → BitVec I) (w : ℕ)
    (a : J → X → ℤ) (z : J → ℤ) (p : J → Fin w → I)
    (hp : ∀ j x, f x ∘ p j = digits w (a j) x) :
    Num f w (fun x => ∑ j, z j * a j x) (w + Fintype.card J*work w) := by
  let e := (Finite.Radix.enum J).symm
  let hh := sumFin f w _ (a ∘ e) (z ∘ e) (p ∘ e) (fun i => hp (e i))
  refine hh.same (fun _ => rfl) ?_
  intro x; funext i
  exact congrArg (digitAt i.val) (e.sum_comp (fun j => z j*a j x))

#print axioms weighted
end
end Astra.Build
