import SlotsClock
import TableSampler
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed

structure SatDim (Γ : Ctx α) (i : α → ℕ) : Prop where
  big : ∀ x, 2^100 ≤ i x
  m : Domain Γ (fun x => Packed.I (i x))
  k : Domain Γ (fun x => Fin (K (i x)))
  t : Domain Γ (fun x => Fin (Packed.U (i x)))
  d : Domain Γ (fun x => Fin (D (i x)))
  label : Domain Γ (fun x => Fin (L (i x)))
  q : Domain Γ (fun x => Fin (Q (i x)))
  b : Domain Γ (fun x => Fin (F (i x)))
  a : Domain Γ (fun x => Fin (A (i x)))
  j : Fast Γ (fun x => Bank.j (i x))
  mask : Domain Γ (fun x => Fin (2*Bank.j (i x)))
  span : Small Γ (fun x => 2^(2*Bank.j (i x)))
  groups : Domain Γ (fun x => Root (i x))
  rows : RowTime Γ (fun x => groupInts (Fixed.relabeled (Packed.canonical (big x)).order))

theorem SatDim.extend {β : Type} {Δ : Ctx β} {g : β → α} (z : SatDim Γ i) (e : Ext Γ Δ g) :
    SatDim Δ (fun y => i (g y)) :=
  ⟨fun _ => z.big _,z.m.extend e,z.k.extend e,z.t.extend e,z.d.extend e,z.label.extend e,z.q.extend e,
    z.b.extend e,z.a.extend e,e.fast z.j,z.mask.extend e,e.small z.span,z.groups.extend e,
    by intro γ Ξ a w; exact z.rows (e.comp w)⟩

lemma satDims (p : Fast Γ i) (s : Small Γ i) (sl : Small Γ l)
    (fit : ∀ x, Packed.Fits Packed.constant (l x) (i x)) : SatDim Γ i := by
  have large (x) := (fit x).1
  have ip (x) := lt_of_lt_of_le (Nat.two_pow_pos _) (large x)
  have pl (x) : 0 < L (i x) := Nat.mul_pos (by decide : 0 < 1008) (ip x)
  have pd (x) : 0 < D (i x) := Nat.mul_pos (by decide : 0 < 4096) (Nat.two_pow_pos _)
  have pf (x) : 0 < F (i x) :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (ip x) _)) (Bank.np _)
  have sm : Small Γ (fun x => Packed.M (i x)) :=
    ((Small.num 2).mul sl).mono fun x => (Packed.run_scale (fit x)).2.2.2.2.2.2
  have st : Small Γ (fun x => Packed.U (i x)) :=
    ((Small.num (2^110)).mul (((Small.num 2).mul sl).pow 2)).mono
      fun x => (Packed.run_scale (fit x)).2.2.2.2.1
  have sd : Small Γ (fun x => D (i x)) :=
    (((Small.num 2).mul sl).pow 2).mono fun x =>
      (Nat.le_mul_of_pos_right _ (pl x)).trans (Packed.run_scale (fit x)).2.2.2.2.2.1
  have sp : Small Γ (fun x => 2^(2*Bank.j (i x))) := (((Small.num 2).mul sl).pow 4).mono
    fun x => (Packed.run_scale (fit x)).2.1
  have sq : Small Γ (fun x => Q (i x)) := (Small.num 2).mul (sp.mono (b:=fun x => Bank.v (i x))
    (fun x => by
      dsimp only [Bank.v,Bank.j]
      rw [show (4:ℕ) = 2^2 by decide, ←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)))
  have kk := (Fast.num 1024).mul p
  have j := ((((Fast.num 504).mul p).add (.num 40)).add ((Fast.num 4).mul p.cnf))
  have g := Fixed_m (p.ix s) (p.ixSmall s) sm
  refine ⟨large,⟨p.satSize s,sm,fun _ => Packed.mp _⟩,
    ⟨(p.pow 4).mul (p.bn s), st.mono (fun x => (Packed.scale (large x)).kt),
      fun x => (Packed.scale (large x)).kp⟩,
    ⟨p.pK s,st,fun x => (show 0 < 17 by decide).trans_le (Packed.scale (large x)).scale⟩,
    ⟨(Fast.num 4096).mul ((Fast.num 2).power (kk.log.add (.num 1)) kk.bits),sd,pd⟩,
    ⟨(Fast.num 1008).mul p,(Small.num 1008).mul s,pl⟩,
    ⟨(Fast.num 2).mul (p.bv s),sq,fun _ => Nat.mul_pos (by decide : 0 < 2) (Bank.vp _)⟩,
    ⟨p.pF s,st.mono (fun x => (Nat.le_mul_of_pos_right _ (Packed.scale (large x)).ap).trans
      (Packed.scale (large x)).ba),pf⟩,
    ⟨(Fast.num (2^20)).mul (p.bn s),st.mono (fun x =>
      (Nat.le_mul_of_pos_left _ (pf x)).trans (Packed.scale (large x)).ba),
      fun x => (Packed.scale (large x)).ap⟩,j,
    ⟨(Fast.num 2).mul j,sp.mono (fun _ => Nat.lt_two_pow_self.le),?_⟩,sp,g.2.1,
    relabeledRows (i:=fun x => Packed.ix (i x)) (m:=fun x => Packed.M (i x)) (fun _ => Fixed.whole _)
      (p.ix s) (p.ixSmall s) g.2.2⟩
  intro x; simp only [finSize,Bank.j]; omega

end
end PriceTime
