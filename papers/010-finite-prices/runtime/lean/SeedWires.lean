import WiredBank
import WireBits
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
open Astra.Cert Astra.Finite.Packed
variable {i o l B : α → ℕ} {x : ∀ y, Seeds (i y) (o y) (l y) (B y)}
attribute [local irreducible] Packed.U Packed.F Packed.A Packed.Q Packed.L Packed.K Packed.M Packed.D Bank.j Astra.Finite.orderedLines

namespace Costs
lemma bitKeys (z : Costs Γ i o l B) (h : KeyT Γ x) :
    KeyT Γ (fun y => (x y).2.1.1.2) ∧ KeyT Γ (fun y => (x y).2.2.1.2) := by
  have b := z.split (x:=x) h
  have m := Fixed_m z.fp z.sp z.sm
  have sd : Small Γ (fun y => Packed.steps (i y)) :=
    z.dims.m.bound.mono fun _ => Nat.div_le_self ..
  have hd : Fast Γ (fun y => Fixed.d (o y)) := (Fast.num (2^131)).mul (z.fp.dist z.sp)
  have st := z.sm.mono (b:=fun y => Fixed.d (o y)) fun _ => Fixed.step_bound _
  exact ⟨(fields (u:=fun y => span (l y) (B y)) (d:=fun y => Packed.steps (i y))
    (v:=fun y => (x y).2.1) b.2.1 z.dims.m (z.dims.groups.plus z.dims.row) z.grid z.sg
    (z.dims.m.length.div (.num 8)) sd).signs,
    (fields (u:=fun y => span (l y) (B y)) (d:=fun y => Fixed.d (o y))
      (v:=fun y => (x y).2.2) b.2.2 m.1 m.2.1 z.grid z.sg hd st).signs⟩
lemma readBig {D : α → Type} [∀ x, Radix (D x)] {n w : α → ℕ}
    (p : FinT Γ n) (u : FinT Γ w) (a : ∀ x, D x → ℕ)
    (r : NatRead Γ a) :
    MapT Γ (fun x (j : D x × Fin (w x)) =>
      digitAt j.2.val (multiplier 256 ^ (n x) * a x j.1)) := by
  intro β Δ g e j f
  have t := Fast.parts (v:=j) f (e.fast u.len)
  exact multDigit (j:=fun y => (j y).2.val) (u:=fun y => n (g y))
    (v:=fun y => a (g y) (j y).1) (p.extn e) (r e _ t.1)
    (Fit.fin t.2 (FinT.idx (u.extn e) (fun y => (j y).2)))
lemma bigDigits (d : SatDim Γ i) (p : FinT Γ i) {a : ∀ y, X (i y)}
    {v : ∀ y, I (i y) → Bool} (k : KeyT Γ a) (h : KeyT Γ v) :
    MapT Γ (fun y (j : Row (Q (i y)) (F (i y)) (A (i y)) × Fin (Bank.W Packed.constant (i y))) =>
      digitAt j.2.val (multiplier 256 ^ (200*i y) * bankEntries (d.big y) (a y) (v y) j.1)) := by
  refine readBig (D:=fun y => Row (Q (i y)) (F (i y)) (A (i y))) (depth p) (wd p)
    (fun y => bankEntries (d.big y) (a y) (v y)) ?_
  intro β Δ g e j f
  have r : Access Δ (fun y => v (g y)) := by
    intro γ Ξ r l b t
    have q := MapT.read (v:=v) d.m.fit (.num _) h (e.comp l) b t
    exact (q.eq (.num (Radix.key _ true))).iff fun _ => (Radix.inj Bool).eq_iff
  exact bankView (d.extend e) (x:=fun y => a (g y)) (e.fast k) (fun y => v (g y)) r j f

lemma groupBits {o : ℕ} (a : Fixed.Bits o → Bool) :
    Build.toGroup ((Fixed.instanceData o).report a) = binWire (Fixed.fixed o) a :=
  Build.toGroup_eq _ (Fixed.capacity o) _
lemma panelBits {i : ℕ} (s : Setup i) (x : X i) (v : I i → Bool) :
    Build.toBank (200*i) (Bank.W Packed.constant i) ((s.data x).report v) =
    mixed (Fixed.relabeled s.order) (s.routes x.1) (s.batch x).data (200*i) (Bank.W Packed.constant i) v :=
  Build.toBank_eq (Fixed.relabeled s.order) (Fixed.re_cap s.order) (s.routes x.1)
    (s.batch x).data (Packed.scale s.big).wide v
lemma fieldTime (z : Costs Γ i o l B) (p : FinT Γ i) (h : KeyT Γ x) :
    MapT Γ (fun y => Pins.fields (Packed.canonical (z.dims.big y)) (x y)) := by
  have m := Fixed_m z.fp z.sp z.sm
  have q : RowTime Γ (fun y => groupInts (Fixed.fixed (o y))) := by
    intro β Δ g e; exact fixedRows z.fp z.sp m.2.2 e
  have b := z.bitKeys (x:=x) h
  let d := z.dims
  let g := d.groups.fit.prod (.fixed (Fin 15))
  simp only [Pins.fields,panelBits,groupBits,mixed]
  apply MapT.join (g.sum (d.row.fit.prod (wd p)))
  · apply MapT.join g
    · exact binTime (v:=fun y => (x y).2.1.1.2) d.m d.rows b.1
    · exact bigDigits d p (a:=fun y => (x y).1) (v:=fun y => (x y).2.1.1.2)
        (z.split (x:=x) h).1 b.1
  · exact binTime (v:=fun y => (x y).2.2.1.2) m.1 q b.2
end Costs

end
end PriceTime
