import SeedFamily

/-! Plug actual seed generation and bitwise matrix products into
the recursive perfect hash tree. -/
namespace Hazard.Build.Costed.Seeds
open Tables BinaryField.Scan Hash Packing
variable {m w k l p u : ℕ}

def spliceRows (m : ℕ) (hw : 0 < w) (f : Family m (bins w)) (eq : k+l = w)
    (x : Family (bins w) k) (y : Family (bins w) l) : Job (Family m w) :=
  let v := bins w
  let a := pairUp (List.finRange v) (x ×ˢ y) (fun t z =>
    freeze (List.finRange v) (show Fin w from ⟨0,hw⟩)
      (fun i => (splice t z.1 z.2 i).cast eq))
  let r := pairUp f a.out fun s t => freeze (List.finRange m) ⟨0,hw⟩ (t ∘ s)
  let bitCost := (m+v+2)^6
  let preprocessing := (f.length+1)*bitCost
  ⟨r.out,preprocessing + loop x.length (loop y.length 3) +
    a.cost + r.cost + (m+v+2)*(a.out.length+r.out.length+1)⟩

def combine (m : ℕ) (hw : 0 < w) (eq : k+l = w)
    (x : Family (bins w) k) (y : Family (bins w) l) :=
  let v := shrinkRows m w
  let z := spliceRows m hw v.out eq x y
  Job.mk z.out (z.cost + v.cost)

theorem combine_ok (m : ℕ) (hw : 0 < w) (hm : 1 < m) (eq : k+l = w)
    (x : Family (bins w) k) (y : Family (bins w) l)
    (hi : m+m ≤ u) (ho : bins w ≤ u) (hs : m*bins w ≤ u) :
    (combine m hw eq x y).out = (branch m hw hm eq x y).out ∧
    (combine m hw eq x y).cost ≤ (branch m hw hm eq x y).cost + familyTime u := by
  obtain ⟨e,h⟩ := shrink_ok hm hi ho hs
  simp only [combine,e]
  exact ⟨rfl,Nat.add_le_add_left h _⟩

def generate : (fuel w m : ℕ) → 0 < w → Job (Family m w)
  | 0,_,_,_ => ⟨[],1⟩
  | i+1,w,m,hw =>
    if single : w = 1 then ⟨[fun _ => ⟨0,hw⟩],2⟩
    else if hm : m ≤ 1 then ⟨[fun _ => ⟨0,hw⟩],2⟩
    else
      let x := generate i (w/2) (bins w) (by omega)
      let y := generate i (w-w/2) (bins w) (by omega)
      let a := combine m hw (by omega) x.out y.out
      ⟨a.out,x.cost+y.cost+a.cost+3⟩


def rowBudget (u : ℕ) := 36*u^2 + 36*u^2 + (36*u^2)*(4*u^2) + 4*u^2

theorem generate_ok (p w m u : ℕ) (hw : 0 < w) (hp : w ≤ p)
    (hu : w ≤ u) (hm : m ≤ 36*w^2) :
    (generate p w m hw).out = (tree p w m hw).out ∧
    (generate p w m hw).cost ≤
      (tree p w m hw).cost + (2*w-1)*familyTime (rowBudget u) := by
  induction p generalizing w m with
  | zero => omega
  | succ p ih =>
    rw [generate,tree]
    by_cases h : w = 1
    · simp [h]
    rw [dif_neg h,dif_neg h]
    by_cases t : m ≤ 1
    · simp [t]
    rw [dif_neg t,dif_neg t]
    dsimp only
    have H := ih (w/2) _ (by omega) (by omega) (by omega) (child_room hw (by omega))
    have K := ih (w-w/2) _ (by omega) (by omega) (by omega) (child_room hw (by omega))
    have mm : m ≤ 36*u^2 := hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
    have v : bins w ≤ 4*u^2 := (range_bins hw).2.le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
    have z := Nat.mul_le_mul mm v
    have D := combine_ok (u:=rowBudget u) m hw (by omega) (show w/2+(w-w/2) = w by omega)
      (tree p (w/2) (bins w) (by omega)).out
      (tree p (w-w/2) (bins w) (by omega)).out
      (by unfold rowBudget; omega) (by unfold rowBudget; omega) (by unfold rowBudget; omega)
    rw [H.1,K.1]
    refine ⟨D.1,?_⟩
    rw [show 2*w-1 = (2*(w/2)-1)+(2*(w-w/2)-1)+1 by omega,Nat.succ_mul,add_mul]
    omega

def fullTime (w : ℕ) := treeTime w + 2*w*familyTime (rowBudget w)

theorem measured_square (hw : 0 < w) (hm : m ≤ 36*w^2) :
    (generate w w m hw).out = (square w m hw hm).val ∧
    (generate w w m hw).cost ≤ fullTime w := by
  obtain ⟨eq,h⟩ := generate_ok w w m w hw le_rfl le_rfl hm
  have H := level w w m w hw le_rfl le_rfl hm
  exact ⟨eq.trans (tree_eq _ _ _ _ le_rfl hm),h.trans (Nat.add_le_add
    (H.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))⟩

theorem family_small {f : Input → ℕ} (h : Small f) :
    Small (fun x => familyTime (f x)) := by
  have one := Packing.number 1
  have a := h.add one
  have d := loop_small a ((a.add (a.add one)).add one)
  have p := loop_small h (d.add one)
  have r := loop_small h ((a.add a).add one)
  have c := (a.add p).add ((loop_small h r).add one)
  have w := vec_small h (Packing.number 2) h
  exact ((w.add w).add w).add (loop_small h (loop_small h (c.add one)))

theorem full_small : Small (fun x => fullTime x.k) := by
  have v := (Packing.number 36).times (smallK.power 2)
  have r := (Packing.number 4).times (smallK.power 2)
  have g := ((v.add v).add (v.times r)).add r
  exact tree_small.add (((Packing.number 2).times smallK).times (family_small g))

#print axioms measured_square
#print axioms full_small

end Hazard.Build.Costed.Seeds
