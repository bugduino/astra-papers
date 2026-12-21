import QuadProgram
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable {α : Type} {Γ : Ctx α} {m q t d l r n : α → ℕ}

theorem rotationTime (u : Fast Γ n) (s : Small Γ n) :
    Rot Γ (fun x => Walk.run (n x)) := by
  have f : Fast Γ (fun x => lev (n x)) := (u.add (.num 1)).log.add (.num 1)
  have p : Small Γ (fun x => 2^lev (n x)) := by
    apply ((Small.num 2).mul (s.add (.num 1))).mono
    intro x; unfold lev; rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by omega))
  have sw := (lengthBits u s).2
  have h : Rot Γ (fun x => Walk.fast (lev (n x))) := by
    intro β Δ g e i y hi hy
    let j (z : β) := lev (n (g z))
    let state (z : β) : Quad.Task (j z) := (i z,y z)
    have h0 := combine (a:=i) (b:=y) hi hy (.num _)
    have w : Small Δ (fun z => width (Radix.key _ (Walk.fast (j z) (state z)))) :=
      (((e.small sw).add (.num 46)).add (.num 1)).mono fun z => Quad.taskWidth _ _
    have h1 := Quad.checked.launch (n:=j) state (e.fast f) (e.small p) h0 w
    exact Fast.parts (v:=fun z => Walk.fast (j z) (state z)) h1 (.num _)
  exact h.power 40

theorem routes {x : ∀ y, Moment.Prefix (m y) (d y) (l y)}
    (ht : ∀ y, 0 < t y) (room : ∀ y, 2^l y + m y*d y/t y ≤ q y)
    (pad : ∀ y, q y*t y ≤ r y*m y)
    (u : Domain Γ (fun y => Fin (m y))) (v : Domain Γ (fun y => Fin (d y)))
    (w : Domain Γ (fun y => Fin (l y))) (b : Fast Γ t)
    (k : Fast Γ (fun y => Radix.key _ (x y)))
    (i : ∀ y, Fin (q y)) (j : ∀ y, Fin (t y))
    (hi : Fast Γ (fun y => (i y).val)) (hj : Fast Γ (fun y => (j y).val))
    (cap : Small Γ q) :
    Fast Γ (fun y => (publicRoutes (ht y) (room y) (pad y) (x y) (i y) (j y)).val) := by
  have r := rotationTime (n:=fun y => d y * l y) (v.length.mul w.length) (v.bound.mul w.bound)
  exact routeTime (x:=x) ht room pad u v w b k r i j hi hj cap

#print axioms rotationTime
#print axioms routes
end
end PriceTime
