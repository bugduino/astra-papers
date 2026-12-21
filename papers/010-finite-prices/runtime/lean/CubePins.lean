import CubeData
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i N B : α → ℕ}
open Astra.Finite.Cubic
attribute [local irreducible] Cubic.t Cubic.v Cubic.b Cubic.a Cubic.q Cubic.d Cubic.L Cubic.M Astra.Finite.orderedLines

theorem Table.tags (z : Table Γ i) :
    Domain Γ (fun x => Cubic.U (i x)) :=
  ⟨(Fast.num 2048).mul z.m.length,(Small.num 2048).mul z.m.bound,
    fun _ => Nat.mul_pos (by decide : 0 < 2048) (Cubic.mp _)⟩

theorem Table.output (z : Table Γ i) : Domain Γ (fun x => P (i x)) :=
  (z.groups.prod (Domain.fixed _ (Fin 15))).plus (z.row.prod z.d')

lemma tagValue {i : ℕ} (x : X i) : Radix.key _ ((Cubic.canonical i).tag x) = Radix.key _ x :=
  keyInject (J:=Cubic.U i → Bool) (by rw [report_size,Fintype.card_fin]; exact Cubic.header i) x

theorem Table.pinValues (z : Table Γ i) {x : ∀ y, X (i y)} {w : ∀ y, I (i y) → Bool}
    (fit : ∀ y, 4096*M (i y) ≤ N y)
    (u : Fast Γ (fun y => Radix.key _ (x y))) (v : Fast Γ (fun y => Radix.key _ (w y)))
    (j : ∀ y, Cubic.U (i y) ⊕ P (i y)) (h : Fast Γ (fun y => Radix.key _ (j y))) :
    Fast Γ (fun y => Radix.key _ (((Cubic.canonical (i y)).ports (fit y) (x y)).bits
      (((Cubic.canonical (i y)).data (x y)).report (w y)) (j y))) := by
  refine casesTime z.tags z.output j h
    (fun y l => Radix.key _ (((Cubic.canonical (i y)).ports (fit y) (x y)).bits
      (((Cubic.canonical (i y)).data (x y)).report (w y)) l)) ?_ ?_
  · intro l hl
    exact Fast.entry (v:=fun y => (Cubic.canonical (i y)).tag (x y)) (i:=l)
      (u.congr fun y => (tagValue (x y)).symm) hl z.tags.length z.tags.bound (.num 2)
  · intro l hl
    exact z.report (x:=x) (w:=w) u v l hl

theorem Table.pinHit (z : Table Γ i) {x : ∀ y, X (i y)} {j : ∀ y, J (i y) (N y)}
    (fit : ∀ y, 4096*M (i y) ≤ N y) (k : Fast Γ (fun y => Radix.key _ (j y))) :
    Hit Γ (fun y => ((Cubic.canonical (i y)).ports (fit y) (x y)).q) j := by
  intro β Δ g e l hl
  apply (((e.fast z.m.length).add hl).eq (e.fast k)).iff
  intro y
  rw [←(Radix.inj (J (i (g y)) (N (g y)))).eq_iff]
  change _ ↔ Radix.key _ (Sum.inr (Sum.inl (l y))) = _
  rw [keyInr,keyInl]

theorem Table.siteHit {x : ∀ y, X (i y)} {j : ∀ y, J (i y) (N y)}
    (fit : ∀ y, 4096*M (i y) ≤ N y) (k : Fast Γ (fun y => Radix.key _ (j y))) :
    Hit Γ (fun y => ((Cubic.canonical (i y)).ports (fit y) (x y)).ix) j := by
  intro β Δ g e l hl
  apply (hl.eq (e.fast k)).iff
  intro y
  rw [←(Radix.inj (J (i (g y)) (N (g y)))).eq_iff]
  change _ ↔ Radix.key _ (Sum.inl (l y)) = _
  rw [keyInl]

end
end PriceTime
