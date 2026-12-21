import SumClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {i N B : α → ℕ}
open Astra.Finite.Cubic

structure Dimensions (Γ : Ctx α) (i : α → ℕ) : Prop where
  m : Domain Γ (fun x => I (i x))
  k : Domain Γ (fun x => Fin (v (i x)))
  t' : Domain Γ (fun x => Fin (t (i x)))
  d' : Domain Γ (fun x => Fin (d (i x)))
  l : Domain Γ (fun x => Fin (L (i x)))
  q' : Domain Γ (fun x => Fin (q (i x)))
  b' : Domain Γ (fun x => Fin (b (i x)))
  a' : Domain Γ (fun x => Fin (a (i x)))

theorem Dimensions.extend {β : Type} {Δ : Ctx β} {g : β → α} (z : Dimensions Γ i) (e : Ext Γ Δ g) :
    Dimensions Δ (fun y => i (g y)) :=
  ⟨z.m.extend e,z.k.extend e,z.t'.extend e,z.d'.extend e,z.l.extend e,z.q'.extend e,
    z.b'.extend e,z.a'.extend e⟩

theorem dims (p : Fast Γ i) (s : Small Γ i) (sn : Small Γ N)
    (fit : ∀ x, 4096*M (i x) ≤ N x) : Dimensions Γ i := by
  have sm : Small Γ (fun x => M (i x)) := sn.mono fun x => (resources (fit x)).1.sites
  have st : Small Γ (fun x => t (i x)) := sn.mono fun x => (run_scale (fit x)).2.1
  have sv : Small Γ (fun x => v (i x)) := st.mono fun x => (Cubic.scale (i x)).kt
  have pb (x) : 0 < b (i x) :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (sp _)) (vp _)
  have pa (x) := (Cubic.scale (i x)).ap
  have pt (x) : 0 < t (i x) := (vp _).trans_le (Cubic.scale _).kt
  have pl (x) : 0 < L (i x) := (show 0 < 4096 by decide).trans_le (lp _)
  exact ⟨⟨p.tableSize s,sm,fun _ => mp _⟩,⟨p.cSize s,sv,fun _ => vp _⟩,⟨p.cK s,st,pt⟩,
    ⟨(Fast.num 4096).mul p.cScale,sm.mono (fun _ => (room _).1),
      fun _ => Nat.mul_pos (by decide : 0 < 4096) (sp _)⟩,
    ⟨p.cLength,((Small.num 28).mul s).add (.num 5040),pl⟩,
    ⟨(Fast.num (2^201)).mul (p.cSize s),(Small.num (2^201)).mul sv,
      fun _ => Nat.mul_pos (Nat.two_pow_pos _) (vp _)⟩,
    ⟨p.cB s,st.mono (fun x => (Nat.le_mul_of_pos_right _ (pa x)).trans (Cubic.scale _).ba),pb⟩,
    ⟨p.cA s,st.mono (fun x => (Nat.le_mul_of_pos_left _ (pb x)).trans (Cubic.scale _).ba),pa⟩⟩

theorem Dimensions.row (z : Dimensions Γ i) :
    Domain Γ (fun x => Row (q (i x)) (b (i x)) (a (i x))) := z.b'.prod (z.q'.prod z.a')
theorem Dimensions.tap (z : Dimensions Γ i) :
    Domain Γ (fun x => Addresses (v (i x)) (b (i x)) (a (i x))) := by
  have w : Domain Γ (fun x => Fin (2*v (i x))) :=
    ⟨(Fast.num 2).mul z.k.length,(Small.num 2).mul z.k.bound,fun _ =>
      Nat.mul_pos (by decide : 0 < 2) (vp _)⟩
  exact w.prod (z.b'.prod z.a')

theorem Dimensions.halves (z : Dimensions Γ i) {x : ∀ y, X (i y)}
    (u : Fast Γ (fun y => Radix.key _ (x y))) :
    Fast Γ (fun y => Radix.key _ (x y).1) ∧ Fast Γ (fun y => Radix.key _ (x y).2) := by
  apply Fast.parts (v:=x) u
  simp only [arrSize,finSize]
  exact (z.t'.length.pow 100).power z.tap.length z.tap.bound

end
end PriceTime
