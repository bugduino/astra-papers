import BatchTime
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
variable {β : Type} {Δ : Ctx β} {g : β → α}
 {I J K L : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (J x)] [∀ x, Radix (K x)] [∀ x, Radix (L x)]
 {n m : α → ℕ}
open Astra.Build

variable {X : α → Type} {f : ∀ x,X x → Build.BitVec (I x)}
 {b : ∀ x,X x → Build.BitVec (J x)} {c : ∀ x,X x → Build.BitVec (K x)}
 {v : ∀ x,Block (f x) (b x) (n x)}

abbrev FinT (Γ : Ctx α) (n : α → ℕ) := Fit Γ (fun x => Fin (n x))
lemma FinT.val (h : FinT Γ n) : Fast Γ n := h.len
lemma FinT.small (h : FinT Γ n) : Small Γ n := h.bd
lemma FinT.idx (h : FinT Γ n) (i : ∀ x, Fin (n x)) : Small Γ (fun x => (i x).val) :=
  h.bd.mono fun x => (i x).isLt.le
lemma Fit.arr (d : Fit Γ I) (s : Fast Γ (fun x => Radix.size (J x))) :
    Fast Γ (fun x => Radix.size (I x → J x)) :=
  (s.power d.len d.bd).congr fun _ => (arrSize ..).symm
def snap {X I J : Type} [Radix I] [Radix J] {f : X → Build.BitVec I}
    {b : X → Build.BitVec J} {n : ℕ} (u : Block f b n) :=
  Radix.key _ (u.read,gates u)
lemma snapSize (s : Fit Γ I) (d : Fit Γ J) (t : FinT Γ n) :
    Fast Γ (fun x => Radix.size ((J x → I x ⊕ Fin (n x)) ×
      (Fin (n x) × Fin 3 → Bool × (I x ⊕ Fin (n x))))) :=
  (d.arr (J:=fun x => I x ⊕ Fin (n x)) (s.sum t).len).mul
    ((t.prod (.fixed (Fin 3))).arr (J:=fun x => Bool × (I x ⊕ Fin (n x)))
      ((Fit.fixed Bool).prod (s.sum t)).len)
lemma Wired.bound (v : ∀ x,Block (f x) (b x) (n x)) (s : Fit Γ I) (d : Fit Γ J)
    (t : FinT Γ n) : Small Γ (fun x => width (snap (v x))) := by
  apply (snapSize s d t).bits.mono
  intro x; exact Nat.succ_le_succ (Nat.log_mono_right
    (Radix.code ((v x).read,gates (v x))).isLt.le)
lemma Wired.save [∀ x,Fintype (J x)] (p : Wired Γ v) (s : Fit Γ I) (d : Fit Γ J)
    (t : FinT Γ n) : Fast Γ (fun x => snap (v x)) := by
  let r := (Fit.fixed (Γ:=Γ) Bool).prod (s.sum t)
  let a := t.prod (.fixed (Fin 3))
  exact combine (a:=fun x => (v x).read) (b:=fun x => gates (v x))
    (p.read.table d (s.sum t).len) (p.gate.table a r.len)
    (a.arr (J:=fun x => Bool × (I x ⊕ Fin (n x))) r.len)
lemma Wired.load (v : ∀ x,Block (f x) (b x) (n x)) (s : Fit Γ I) (d : Fit Γ J)
    (t : FinT Γ n) (h : Fast Γ (fun x => snap (v x))) : Wired Γ v := by
  let r := (Fit.fixed (Γ:=Γ) Bool).prod (s.sum t)
  let a := t.prod (.fixed (Fin 3))
  have p := Fast.parts (v:=fun x => ((v x).read,gates (v x))) h
    (a.arr (J:=fun x => Bool × (I x ⊕ Fin (n x))) r.len)
  exact ⟨MapT.read d (s.sum t).len p.1,MapT.read a r.len p.2⟩

theorem climb (t : FinT Γ n) (a : ∀ x, (j : ℕ) → j ≤ n x → ℕ)
    (z : Fast Γ (fun x => a x 0 (Nat.zero_le _)))
    (w : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ j, FinT Δ j →
      ∀ h : ∀ y, j y ≤ n (g y), Small Δ (fun y => width (a (g y) (j y) (h y))))
    (step : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ j, FinT Δ j →
      ∀ h : ∀ y, j y < n (g y), Fast Δ (fun y => a (g y) (j y) (h y).le) →
        Fast Δ (fun y => a (g y) (j y+1) (h y))) :
    Fast Γ (fun x => a x (n x) le_rfl) := by
  let f (x) (j : ℕ) := if h : j ≤ n x then a x j h else 0
  let k := fun y : Step n => y.2.val
  have b : Small (push Γ n) k := (t.bd.lift n).mono fun y => Nat.le_of_lt_succ y.2.isLt
  have m : Small (push Γ n) (fun y => width (f y.1 (k y))) := by
    have r := w (Ext.step Γ n) k ⟨Fast.counter t.bd,b⟩ (fun y => Nat.le_of_lt_succ y.2.isLt)
    exact r.mono fun y => by simp [f,dif_pos (show k y ≤ _ from Nat.le_of_lt_succ y.2.isLt)]
  apply (Fast.loop t.val t.small f (by simpa [f]) m ?_).congr
  · intro x; simp [f]
  · have e := Ext.state Γ n f
    have kf : Fast (state Γ n f) k := Fast.arg 1 (fun _ => rfl) b.widths
    have s : Fast (state Γ n f) (fun y => f y.1 (k y)) := Fast.arg 0 (fun _ => rfl) m
    let P (y : Step n) := k y < n y.1
    have test : Test (state Γ n f) P := kf.lt (e.fast t.val)
    apply test.branch
    · have r := Ext.only (state Γ n f) P
      apply (step (e.comp r) (fun y => k y.val) ⟨r.fast kf,r.small b⟩ (fun y => y.property)
        ((r.fast s).congr (fun y => dif_pos (show k y.val ≤ _ from y.property.le)))).congr
      intro y; exact (dif_pos (show k y.val+1 ≤ _ from y.property)).symm
    · apply (Fast.num 0).congr
      intro y; unfold f; rw [dif_neg (show ¬ k y.val+1 ≤ _ from y.property)]

end
end PriceTime
