import LineProgram
import FullWalk
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {k t b a : α → ℕ}

theorem rawTime
    (c f : ∀ x, Line (k x) (t x) (b x))
    (m : ∀ y : ∀ x, Fin (b x*(2*k x)+t x), Fast Γ (fun x => (y x).val) →
      Fast Γ (fun x => (c x (y x)).val) ∧ Fast Γ (fun x => (f x (y x)).val))
    (w : ∀ x, Mix (k x) (t x) (b x) (a x))
    (l : ∀ x, Fin (b x) × Fin (a x)) (i : ∀ x, Fin (2*k x)) (j : ∀ x, Fin (t x))
    (uk : Fast Γ k) (ul : Fast Γ (fun x => (l x).1.val))
    (ui : Fast Γ (fun x => (i x).val)) (uj : Fast Γ (fun x => (j x).val))
    (uw : Fast Γ (fun x => (w x (i x,l x)).val)) :
    Fast Γ (fun x => Astra.raw (c x,f x,w x) (l x) (i x) (j x)) := by
  let r (x : α) := start (k x) (l x).1 + (i x).val
  have r1 (x) : r x < b x*(2*k x)+t x := Nat.lt_add_right _ (start_full (l x).1 (i x))
  have r2 (x) : r x + (j x).val < b x*(2*k x)+t x :=
    Nat.add_lt_add (start_full (l x).1 (i x)) (j x).isLt
  have r3 (x) : (j x).val < b x*(2*k x)+t x := Nat.lt_add_left _ (j x).isLt
  have ur : Fast Γ r := (ul.mul ((Fast.num 2).mul uk)).add ui
  have z := uw.mul (((m (fun x => ⟨_,r1 x⟩) ur).1.mul
    (m (fun x => ⟨_,r2 x⟩) (ur.add uj)).2).mul (m (fun x => ⟨_,r3 x⟩) uj).1)
  apply z.congr
  intro x
  unfold Astra.raw readLine
  dsimp only
  rw [dif_pos (r1 x),dif_pos (r2 x),dif_pos (r3 x)]

end
end PriceTime
