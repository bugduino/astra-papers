import Positions
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i o l B : α → ℕ}
open Astra.Cert Astra.Finite.Packed

def span (l B : ℕ) := 8*(Packed.cap l B+1)
lemma spanEq (l B : ℕ) : span l B = tw (5*l+1) B := by
  unfold span Packed.cap depthCap Packed.Site tw; rw [Fintype.card_fin]

lemma stepsPositive (i : ℕ) : 0 < Packed.steps i := by
  have hp : 0 < H i := Fixed.pos _
  unfold Packed.steps; rw [Packed.count]; omega

structure Costs (Γ : Ctx α) (i o l B : α → ℕ) : Prop where
  fit : ∀ x, Packed.Fits Packed.constant (l x) (i x)
  room : ∀ x, Fixed.factor (l x) * Fixed.dist (o x) ≤ l x
  dims : SatDim Γ i
  fp : Fast Γ o
  sp : Small Γ o
  sm : Small Γ (fun x => Fixed.M (o x))
  fl : Fast Γ l
  sl : Small Γ l
  grid : Fast Γ (fun x => span (l x) (B x))
  sg : Small Γ (fun x => span (l x) (B x))
  rows : Fast Γ (fun x => Fintype.card (Rows (i x)))
  bw : Fast Γ (fun x => bound (i x))

lemma costs (p : Fast Γ i) (s : Small Γ i) (v : Fast Γ o) (r : Small Γ o)
    (n : Fast Γ l) (sn : Small Γ l) (b : Fast Γ B) (sb : Small Γ B)
    (fit : ∀ x, Packed.Fits Packed.constant (l x) (i x))
    (depth : ∀ x, Fixed.factor (l x)*Fixed.dist (o x) ≤ l x) : Costs Γ i o l B := by
  have m : Small Γ (fun x => M (i x)) :=
    ((Small.num 2).mul sn).mono fun x => (Packed.run_scale (fit x)).2.2.2.2.2.2
  have k := (((Fast.num 5).mul n).add (.num 1)).tw' b
  have sk := (((Small.num 5).mul sn).add (.num 1)).tw' sb
  have d := satDims p s sn fit
  refine ⟨fit,depth,d,v,r,sn.mono (fun x => (Fixed.budget (depth x)).1),n,sn,
    k.congr (fun _ => (spanEq ..).symm),sk.mono (fun _ => (spanEq ..).le),p.pD s,?_⟩
  have w : Fast Γ (fun x => Bank.w (i x)) := (Fast.num 4096).mul ((Fast.num 1024).mul p)
  apply ((Fast.num 2).power w (m.mono fun x => Packed.w_le (fit x).1)).congr
  intro x; unfold Packed.bound; rw [max_eq_right (Nat.two_pow_pos _)]

lemma leftSize (z : Costs Γ i o l B) :
    Fast Γ (fun x => Radix.size (Left (i x) (l x) (B x))) := by
  have s : Small Γ (fun x => M (i x)) := z.dims.m.bound
  have m : Fast Γ (fun x => M (i x)) := z.dims.m.length
  have u := m.raw z.rows z.grid (m.div (.num 8)) s
    (s.mono fun x => Packed.rows (z.fit x).1) z.sg (s.mono fun _ => Nat.div_le_self ..)
  apply u.congr
  intro x; unfold Left; rw [rsize,Astra.Finite.grid,rawLaw,Fintype.card_fin]; rfl

lemma rightSize (z : Costs Γ i o l B) :
    Fast Γ (fun x => Radix.size (Right (o x) (l x) (B x))) := by
  apply (z.fp.fCount z.sp z.grid z.sg z.sm).congr
  intro x; unfold Right; rw [rsize,Astra.Finite.grid,rawLaw,Fixed.whole]; rfl

theorem Costs.split (z : Costs Γ i o l B) {x : ∀ y, Seeds (i y) (o y) (l y) (B y)}
    (h : Fast Γ (fun y => Radix.key _ (x y))) :
    Fast Γ (fun y => Radix.key _ (x y).1) ∧ Fast Γ (fun y => Radix.key _ (x y).2.1) ∧
      Fast Γ (fun y => Radix.key _ (x y).2.2) := by
  have u := Fast.parts (v:=x) h ((leftSize z).mul (rightSize z))
  exact ⟨u.1, Fast.parts (v:=fun y => (x y).2) u.2 (rightSize z)⟩

end
end PriceTime
