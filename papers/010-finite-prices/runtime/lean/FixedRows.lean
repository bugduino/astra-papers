import Tower
import EvalClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
variable {α β : Type} {Γ : Ctx α} {Δ : Ctx β} {g : β → α}

theorem Ext.refl (Γ : Ctx α) : Ext Γ Γ id := ⟨fun h => h,fun h => h⟩
lemma fixedBranch {X : Type} [Fintype X] [Radix X] (f : α → X → ℕ) {j : α → X}
    (h : Fast Γ (fun x => Radix.key _ (j x))) (w : ∀ i, Fast Γ (fun x => f x i)) :
    Fast Γ (fun x => f x (j x)) := by
  have t (s : Finset X) : Fast Γ (fun x => ∑ i ∈ s, if j x = i then f x i else 0) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact .num _
    | @insert a s e ih =>
      simp only [sum_insert e]
      have m : Test Γ (fun x => j x = a) := (h.eq (.num (Radix.key _ a))).iff fun _ =>
        (Radix.inj X).eq_iff
      exact (m.select (w a) (.num 0)).add ih
  exact (t univ).congr fun x => by simp

lemma Rot.stages {I : α → Type} [∀ x, Radix (I x)] {P : Type} [Radix P]
    {G : ∀ x, Net (I x) P} (h : Rot Γ G) (n : ℕ) (j : Fin (n+1)) (v : ∀ x, Walk.Path (I x) P n)
    (k : Fast Γ (fun x => Radix.key _ (v x))) :
    Fast Γ (fun x => Radix.key _ (stage (G x) n j (v x))) := by
  induction n with
  | zero => simp only [stage,Equiv.refl_apply]; exact k
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp only [stage,Fin.cases_zero,Equiv.refl_apply]; exact k
    | succ j =>
      have p := Fast.parts (v:=v) k (.num _)
      have t := unfoldArray (x:=fun x => (v x).2) p.2 (.num _)
      let w := fun x => Walk.split P n (v x).2
      let z := fun x => G x ((v x).1,(w x).2)
      have r := h (Ext.refl Γ) (fun x => (v x).1) (fun x => (w x).2) p.1 t.2
      let y := fun x => stage (G x) n j ((z x).1,(w x).1)
      have m := ih j (fun x => ((z x).1,(w x).1))
        (combine (a:=fun x => (z x).1) (b:=fun x => (w x).1) r.1 t.1 (.num _))
      have c := Fast.parts (v:=y) m (.num _)
      have u := foldArray (x:=fun x => (y x).2) (y:=fun x => (z x).2) c.2 r.2 (.num _)
      simp only [stage,Fin.cases_succ]
      exact combine (a:=fun x => (y x).1)
        (b:=fun x => (Walk.split P n).symm ((y x).2,(z x).2)) c.1 u (.num _)

lemma in_cell {I P Q X : Type} [Fintype I] [Fintype P] [Fintype Q] [Fintype X]
    (H : Groups P Q) (e : X ≃ I × P) (x : X) (i : I) (q : Q) :
    x ∈ Fixed.cell H e i q ↔ (e x).1 = i ∧ (e x).2 ∈ H q := by
  simpa only [Prod.mk.eta,Equiv.symm_apply_apply] using Fixed.cell_in H e (e x).1 (e x).2 i q

lemma fixedRows {n : α → ℕ} (u : Fast Γ n) (s : Small Γ n)
    (b : Small Γ (fun x => 2^(84*n x))) : RowTime Γ (fun x => groupInts (Fixed.fixed (n x))) := by
  have r := towerTime u s b
  intro β Δ g e row k i v
  have z := Fast.parts (v:=row) k (((e.fast (nodes u s b).length)).mul (.num _))
  have p := Fast.parts (v:=fun x => (row x).2) z.2 (.num _)
  let a := fun x => stage (long (n (g x))) 9 (row x).1 (i x)
  have rg : Rot Δ (fun x => long (n (g x))) := by
    intro γ Ξ l f; exact r (e.comp f)
  have w : Fast Δ (fun x => Radix.key _ (a x)) :=
    fixedBranch (fun x j => Radix.key _ (stage (long (n (g x))) 9 j (i x)))
      (j:=fun x => (row x).1) z.1 (fun j => rg.stages 9 j i v)
  have m := Fast.parts (v:=a) w (.num _)
  have y := combine (a:=fun x => (a x).2) (b:=fun x => (row x).2.2) m.2 p.2 (.num _)
  have w' := fixedMap (fun z : Fixed.Segment × Fin Fixed.boxes =>
    decide (z.1 ∈ Fixed.table.choose z.2)) (a:=fun x => ((a x).2,(row x).2.2)) y
  have t := (m.1.eq p.1).and (w'.eq (.num (Radix.key Bool true)))
  have d : Test Δ (fun x => i x ∈ Fixed.fixed (n (g x)) (row x)) := by
    apply t.iff
    intro x; unfold Fixed.fixed Fixed.allGroups
    rw [in_cell, (Radix.inj _).eq_iff,(Radix.inj Bool).eq_iff,decide_eq_true_eq]
  exact (d.select (.num 1) (.num 0)).congr fun x => by
    unfold groupInts; by_cases h : i x ∈ Fixed.fixed (n (g x)) (row x) <;> simp [h]
#print axioms fixedRows
end
end PriceTime
