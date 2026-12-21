import JointCosts
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed
variable {x : ∀ y, Seeds (i y) (o y) (l y) (B y)} {j : ∀ y, Site (l y)}

lemma zeroSigned (Γ : Ctx α) : Signed Γ (fun _ => 0) :=
  ⟨_,_,.num 0,.num 0,fun _ => by simp⟩

lemma leftTime (z : Costs Γ i o l B) (h : Fast Γ (fun y => Radix.key _ (x y)))
    (k : Fast Γ (fun y => (j y).val)) :
    Signed Γ (fun y =>
      integerEval (joint (z.fit y) (z.room y) (x y).1).left (x y).2.1
        (Packed.matrix (Packed.canonical (z.fit y).1) (x y).1) 0 (j y)) := by
  have v := z.split (x:=x) h
  have d := z.dims
  have m : Fast Γ (fun x => M (i x)) := d.m.length
  have sd : Small Γ (fun x => Packed.steps (i x)) :=
    d.m.bound.mono fun _ => Nat.div_le_self ..
  have r : Domain Γ (fun x => Rows (i x)) := d.groups.plus d.row
  have hit : Hit Γ (fun y => (joint (z.fit y) (z.room y) (x y).1).left) j := by
    intro β Δ g e b f
    apply (((e.fast z.fl).add f).eq (e.fast k)).iff
    intro y
    rw [Fin.ext_iff,(located _ _ _).1]
    rfl
  exact eval (u:=fun y => span (l y) (B y)) (d:=fun y => Packed.steps (i y))
    (v:=fun y => (x y).2.1) (j:=j) (pin:=fun _ => 0) v.2.1 d.m r z.grid z.sg
    (m.div (.num 8)) sd (fun _ => stepsPositive _) hit
    (d.matrix (x:=fun y => (x y).1) v.1) (zeroSigned Γ)

lemma rightTime (z : Costs Γ i o l B) (h : Fast Γ (fun y => Radix.key _ (x y)))
    (k : Fast Γ (fun y => (j y).val)) :
    Signed Γ (fun y =>
      integerEval (joint (z.fit y) (z.room y) (x y).1).right (x y).2.2
        (groupInts (Fixed.fixed (o y))) 0 (j y)) := by
  have v := z.split (x:=x) h
  have m := Fixed_m z.fp z.sp z.sm
  have r : RowTime Γ (fun y => groupInts (Fixed.fixed (o y))) := by
    intro β Δ g e; exact fixedRows z.fp z.sp m.2.2 e
  have hd : Fast Γ (fun y => Fixed.d (o y)) := (Fast.num (2^131)).mul (z.fp.dist z.sp)
  have sd := z.sm.mono (b:=fun y => Fixed.d (o y)) fun _ => Fixed.step_bound _
  have pd (y : α) : 0 < Fixed.d (o y) := Nat.mul_pos (Nat.two_pow_pos _) (Fixed.pos _)
  have hit : Hit Γ (fun y => (joint (z.fit y) (z.room y) (x y).1).right) j := by
    intro β Δ g e b f
    apply (((e.fast z.fl).add ((e.fast z.dims.m.length).add f)).eq (e.fast k)).iff
    intro y
    rw [Fin.ext_iff,(located _ _ _).2]
    rfl
  exact eval (u:=fun y => span (l y) (B y)) (d:=fun y => Fixed.d (o y))
    (v:=fun y => (x y).2.2) (j:=j) (pin:=fun _ => 0) v.2.2 m.1 m.2.1 z.grid z.sg
    hd sd pd hit r (zeroSigned Γ)

end
end PriceTime
