import HashTree
import ColorClock

/-! A binary tree with w terminal colors has 2w-1 vertices.
Every recursive call pays for its full, unfiltered cross products. -/
namespace Hazard.Build.Costed
open Tables BinaryField.Scan
variable {m w k l p u : ℕ}

def nodeTime (u : ℕ) :=
  let v := u*(u*u)
  (u+1)*(u+u+2)^6 + loop u (loop u 3) +
    pairTime u (u*u) (loop u 2) + pairTime u v (loop u 2) +
    (u+u+2)*(v+u*v+1)+3

theorem frozen {A B : Type} [DecidableEq A] (xs : List A) (d : B) (f : A → B)
    (h : xs.length ≤ u) : (freeze xs d f).cost ≤ loop u 2 :=
  (freeze_le _ _ _).trans (loop_le h le_rfl)

theorem branch_le (m : ℕ) (hw : 0 < w) (hm : 1 < m) (eq : k+l = w)
    (x : Family (bins w) k) (y : Family (bins w) l)
    (a : m ≤ u) (b : bins w ≤ u) (c : (shrink m w hm).val.length ≤ u)
    (d : x.length ≤ u) (e : y.length ≤ u) :
    (branch m hw hm eq x y).cost+3 ≤ nodeTime u := by
  let v := bins w
  let f := (shrink m w hm).val
  let g := fun t (z : (Fin v → Fin k) × (Fin v → Fin l)) =>
    freeze (List.finRange v) (show Fin w from ⟨0,hw⟩)
      (fun i => (Hash.splice t z.1 z.2 i).cast eq)
  let A := pairUp (List.finRange v) (x ×ˢ y) g
  let r := fun (s : Fin m → Fin v) (t : Fin v → Fin w) =>
    freeze (List.finRange m) (show Fin w from ⟨0,hw⟩) (t ∘ s)
  let R := pairUp f A.out r
  have B : (List.finRange v).length ≤ u := List.length_finRange.le.trans b
  have D : (x ×ˢ y).length ≤ u*u := by rw [List.length_product];exact Nat.mul_le_mul d e
  have E : A.out.length ≤ u*(u*u) := by
    rw [show A = pairUp _ _ g from rfl,pair_eq,List.length_map,List.length_product]
    exact Nat.mul_le_mul B D
  have F : R.out.length ≤ u*(u*(u*u)) := by
    rw [show R = pairUp _ _ r from rfl,pair_eq,List.length_map,List.length_product]
    exact Nat.mul_le_mul c E
  have G := (pair_le _ _ g (loop u 2) (fun _ _ _ _ => frozen _ _ _ B)).trans
    (pair_mono B D le_rfl)
  have H := (pair_le f A.out r (loop u 2) (fun _ _ _ _ =>
    frozen _ _ _ (List.length_finRange.le.trans a))).trans (pair_mono c E le_rfl)
  have L := Nat.add_le_add_right (Nat.add_le_add a b) 2
  have T := Nat.mul_le_mul (Nat.add_le_add_right c 1) (Nat.pow_le_pow_left L 6)
  have U := loop_le d (loop_le e (le_refl 3))
  have V := Nat.mul_le_mul L (Nat.add_le_add_right (Nat.add_le_add E F) 1)
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add T U) G) H) V) _

def envelope (w : ℕ) := 36*w^2 + (36*w^2)*(4*w^2) + 2^(32*w)

theorem level (p w m u : ℕ) (hw : 0 < w) (hp : w ≤ p)
    (hu : w ≤ u) (hm : m ≤ 36*w^2) :
    (tree p w m hw).cost ≤ (2*w-1)*nodeTime (envelope u) := by
  induction p generalizing w m with
  | zero => omega
  | succ p ih =>
    have pos : 2 ≤ nodeTime (envelope u) := by unfold nodeTime; dsimp; omega
    have top := pos.trans (Nat.le_mul_of_pos_left _ (show 0 < 2*w-1 by omega))
    rw [tree]
    split
    · exact top
    split
    · exact top
    rename_i large many
    have g := child_room (k:=w/2) hw (by omega)
    have h := child_room (k:=w-w/2) hw (by omega)
    have l := ih _ _ (by omega) (by omega) (by omega) g
    have r := ih _ _ (by omega) (by omega) (by omega) h
    have mm : m ≤ 36*u^2 := hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
    have v : bins w ≤ 4*w^2 := (range_bins hw).2.le
    have q : 4*w^2 ≤ 4*u^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
    have child (i : ℕ) (hi : 0 < i) (pi : i ≤ p) (il : i ≤ w)
        (sm : bins w ≤ 36*i^2) :
        (tree p i (bins w) hi).out.length ≤ envelope u := by
      have e : 2^(32*i) ≤ 2^(32*u) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (il.trans hu))
      exact (tree_len _ _ _ hi pi sm).trans (e.trans (Nat.le_add_left _ _))
    have lim : (shrink m w (by omega)).val.length ≤ envelope u :=
      ((shrink m w (by omega)).property hw).1.trans
        ((Nat.mul_le_mul mm q).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    have c := branch_le m hw (by omega) (show w/2 + (w-w/2) = w by omega)
      _ _ (show m ≤ envelope u from mm.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      ((show bins w ≤ 36*u^2 by omega).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))) lim (child _ (by omega) (by omega) (by omega) g)
      (child _ (by omega) (by omega) (by omega) h)
    have e : 2*w-1 = (2*(w/2)-1)+(2*(w-w/2)-1)+1 := by omega
    rw [e,Nat.succ_mul,add_mul]
    simp only
    rw [add_assoc _ _ 3]
    exact Nat.add_le_add (Nat.add_le_add l r) c

def treeTime (k : ℕ) := 2*k * nodeTime (envelope k)
open Packing

theorem node_small {f : Input → ℕ} (h : Small f) :
    Small (fun x => nodeTime (f x)) := by
  have v := h.times (h.times h)
  have w := (h.add h).add (number 2)
  have three := number 3
  have prod {d : Input → ℕ} (z : Small d) :
      Small (fun x => pairTime (f x) (d x) (loop (f x) 2)) :=
    (loop_small (h.times z) (loop_small h (number 2))).add (loop_small h (loop_small z three))
  have a := ((h.add (number 1)).times (w.power 6)).add (loop_small h (loop_small h three))
  exact (((a.add (prod (h.times h))).add (prod v)).add
    (w.times ((v.add (h.times v)).add (number 1)))).add three

theorem tree_small : Small (fun x => treeTime x.k) := by
  have w := (number 36).times (smallK.power 2)
  have p : Small (fun x => 2^(32*x.k)) := by
    refine dominated (twoK.power 32) fun x => ?_
    rw [← pow_mul,mul_comm 32]
  exact ((number 2).times smallK).times
    (node_small ((w.add (w.times ((number 4).times (smallK.power 2)))).add p))

end Hazard.Build.Costed
