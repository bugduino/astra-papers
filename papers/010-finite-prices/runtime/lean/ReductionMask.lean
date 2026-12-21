import ReductionWord
namespace PriceTime.Extension
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Cubic.index Cubic.canonical
variable {α : Type} {Γ : Ctx α}

variable {l m : α → ℕ} {u : ∀ x, Bits (l x)} {A B C : α → Type}
    [∀ x,Radix (A x)] [∀ x,Radix (B x)] [∀ x,Radix (C x)]

lemma symbolTime (d : Domain Γ (fun x => Fin (l x))) (p : PriceTime.Read Γ u)
    (j : α → ℕ) (k : Fast Γ j) : Fast Γ (fun x => symbol (u x) (j x)) := by
  let i (x : α) : Fin (l x) := ⟨j x % l x,Nat.mod_lt _ (d.pos x)⟩
  have t := p (g:=id) ⟨fun h => h,fun h => h⟩ i (k.mod d.length)
  apply ((k.lt d.length).select t
    ((k.eq ((Fast.num 5).mul d.length)).select (.num 1) (.num 2))).congr
  intro x
  by_cases h : j x < l x
  · simp [symbol,i,h,finSize,Nat.mod_eq_of_lt h]
  · simp [symbol,h,finSize]

theorem maskTime (d : Domain Γ (fun x => Fin (l x))) (p : PriceTime.Read Γ u)
    (a : Domain Γ A) (b : Domain Γ B) (c : Domain Γ C)
    (g : Domain Γ (fun x => Fin (m x))) :
    Emits Γ (A:=fun x => Layout (A x) (B x) (C x) (Fin (m x))) (fun x j => mask (u x) j) := by
  let D := a.plus ((b.plus c).plus g)
  apply emit D
  apply Signed.ofNat
  let e := Ext.query Γ (fun x => Layout (A x) (B x) (C x) (Fin (m x)))
  apply casesTime (a.extend e) (((b.plus c).plus g).extend e) Sigma.snd D.input
    (fun z j => mask (u z.1) j)
  · exact fun _ _ => .num 2
  intro j r
  apply casesTime ((b.plus c).extend e) (g.extend e) j r
    (fun z i => mask (A:=A z.1) (u z.1) (.inr i))
  · exact fun _ _ => .num 2
  exact fun i k => symbolTime (d.extend e) (p.extend e) (fun z => (i z).val) k
end
end PriceTime.Extension
