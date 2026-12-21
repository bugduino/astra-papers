import TensorStep
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α}
open Astra.Build
variable {X : α → Type} {J K : Type} [Fintype J] [Fintype K] [Radix J] [Radix K]
  {n m w : α → ℕ} {r : ℕ}

section
variable {d j : ℕ}
def graft (h : j ≤ d) (z : Fin d → J) (v : Fin j → J) (i : Fin d) : J :=
  if g : i.val < d-j then z i else v ⟨i.val-(d-j),by omega⟩
def patchAt (z : Fin d → J) (p : ℕ) (u : J) (i : Fin d) :=
  if i.val = p then u else z i
omit [Fintype J] [Radix J] in
lemma graft_step (h : j < d) (z : Fin d → J) (u : J) (v : Fin j → J) :
    graft h z (Fin.cons u v) = graft h.le (patchAt z (d-(j+1)) u) v := by
  funext i
  unfold graft patchAt
  by_cases t : i.val < d-(j+1)
  · rw [dif_pos t,dif_pos (by omega),if_neg (by omega)]
  rw [dif_neg t]
  by_cases e : i.val = d-(j+1)
  · rw [dif_pos (by omega),if_pos e]
    have eq : (⟨i.val-(d-(j+1)),by omega⟩ : Fin (j+1)) = 0 := Fin.ext (by simp [e])
    rw [eq,Fin.cons_zero]
  · have l : d-j ≤ i.val := by omega
    rw [dif_neg (by omega)]
    have eq : (⟨i.val-(d-(j+1)),by omega⟩ : Fin (j+1)) =
        (⟨i.val-(d-j),by omega⟩ : Fin j).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [eq,Fin.cons_succ]
omit [Fintype J] [Radix J] in
lemma graft_end (z v : Fin d → J) : graft le_rfl z v = v := by
  funext i; simp [graft]
end
omit [Fintype J] in
lemma patchTime (t : FinT Γ n) {z : ∀ x,Fin (n x) → J} (k : KeyT Γ z)
    {p : α → ℕ} (a : Fast Γ p) {u : α → J} (b : KeyT Γ u) :
    KeyT Γ (fun x => patchAt (z x) (p x) (u x)) := by
  apply MapT.table _ t (.num _)
  intro β Δ g e i h
  have v := MapT.read (v:=z) t (.num _) k e i h
  apply ((h.eq (e.fast a)).select (e.fast b) v).congr
  intro y
  dsimp only [patchAt]
  split
  · rename_i h; rw [if_pos (show (i y).val = _ from h)]
  · rename_i h; rw [if_neg (show ¬(i y).val = _ from h)]
omit [Fintype J] in
lemma defaultWord [Nonempty J] (t : FinT Γ n) :
    KeyT Γ (fun x (_ : Fin (n x)) => Classical.arbitrary J) :=
  (MapT.const (.num _)).table t (.num _)

end
end PriceTime
