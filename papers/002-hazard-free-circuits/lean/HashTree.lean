import RawProfiles
import LookupTable

/-! Eager construction of the balanced part of the perfect hash
family. Pay for every cut, with all pairs of left and right maps. -/
namespace Hazard.Build.Costed
open Tables BinaryField.Scan Hash
variable {m w k l p : ℕ}

abbrev Family (m w : ℕ) := List (Fin m → Fin w)

def branch (m : ℕ) (hw : 0 < w) (hm : 1 < m) (eq : k+l = w)
    (x : Family (bins w) k) (y : Family (bins w) l) : Job (Family m w) :=
  let v := bins w
  let f := (shrink m w hm).val
  let a := pairUp (List.finRange v) (x ×ˢ y) (fun t z =>
    freeze (List.finRange v) (show Fin w from ⟨0,hw⟩)
      (fun i => (splice t z.1 z.2 i).cast eq))
  let r := pairUp f a.out fun s t => freeze (List.finRange m) ⟨0,hw⟩ (t ∘ s)
  let bitCost := (m+v+2)^6
  let preprocessing := (f.length+1)*bitCost
  ⟨r.out,preprocessing + loop x.length (loop y.length 3) +
    a.cost + r.cost + (m+v+2)*(a.out.length+r.out.length+1)⟩

theorem branch_eq (m : ℕ) (hw : 0 < w) (hm : 1 < m) (eq : k+l = w)
    (x : Family (bins w) k) (y : Family (bins w) l)
    (hx : Perfect k x) (hy : Perfect l y) (hl : 0 < l) (room : k+l ≤ bins w) :
    (branch m hw hm eq x y).out =
      (chain ((shrink m w hm).property hw).2
        (show {H : Family (bins w) w //
          H.length ≤ bins w*(x.length*y.length) ∧ Perfect w H} from
          by have A := fork hx hy room hl; rw [eq] at A; exact A).property.2).val := by
  subst w
  simp only [branch,pair_eq,freeze_eq _ List.mem_finRange, Fin.cast_refl]
  rfl

def tree : (fuel w m : ℕ) → 0 < w → Job (Family m w)
  | 0,_,_,_ => ⟨[],1⟩
  | i+1,w,m,hw =>
    if single : w = 1 then ⟨[fun _ => ⟨0,hw⟩],2⟩
    else if hm : m ≤ 1 then ⟨[fun _ => ⟨0,hw⟩],2⟩
    else
      let x := tree i (w/2) (bins w) (by omega)
      let y := tree i (w-w/2) (bins w) (by omega)
      let a := branch m hw (by omega) (by omega) x.out y.out
      ⟨a.out,x.cost+y.cost+a.cost+3⟩

theorem child_room (hw : 0 < w) (hi : w ≤ 3*k) : bins w ≤ 36*k^2 := by
  calc
    bins w ≤ 4*w^2 := (range_bins hw).2.le
    _ ≤ 4*(3*k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
    _ = _ := by ring

theorem tree_eq (p w m : ℕ) (hw : 0 < w) (hp : w ≤ p) (hm : m ≤ 36*w^2) :
    (tree p w m hw).out = (square w m hw hm).val := by
  induction p generalizing w m with
  | zero => omega
  | succ p ih =>
    rw [tree,square]
    by_cases h : w = 1
    · subst w; simp
    rw [dif_neg h,dif_neg h]
    by_cases t : m ≤ 1
    · rw [dif_pos t,dif_pos t]
    rw [dif_neg t,dif_neg t]
    dsimp only
    rw [ih _ _ _ (by omega) (child_room hw (by omega)),
        ih _ _ _ (by omega) (child_room hw (by omega))]
    have room : w/2+(w-w/2) ≤ bins w := by
      have hq := (range_bins hw).1
      have := Nat.le_self_pow (by decide : 2 ≠ 0) w
      omega
    rw [branch_eq _ _ _ _ _ _ (square _ _ _ _).property.2
      (square _ _ _ _).property.2 (by omega) room]

theorem tree_len (p w m : ℕ) (hw : 0 < w) (hp : w ≤ p) (hm : m ≤ 36*w^2) :
    (tree p w m hw).out.length ≤ 2^(32*w) := by
  rw [tree_eq p w m hw hp hm,pow_mul]
  have c := (square w m hw hm).property.1
  exact ((Nat.le_mul_of_pos_right _ (by positivity)).trans c).trans
    (Nat.pow_le_pow_left (by decide) _)

end Hazard.Build.Costed
