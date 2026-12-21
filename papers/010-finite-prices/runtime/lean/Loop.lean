import Scan

namespace PriceTime
open Finset
variable {α : Type} {Γ : Ctx α} {n : α → ℕ}

def state (Γ : Ctx α) (n : α → ℕ) (f : α → ℕ → ℕ) : Ctx (Step n) :=
  ⟨fun z => Γ.size z.1,fun z => f z.1 z.2.val :: z.2.val :: Γ.args z.1⟩

lemma Fast.loop (h : Fast Γ n) (s : Small Γ n) (f : α → ℕ → ℕ)
    (a : Fast Γ (fun x => f x 0))
    (size : Small (push Γ n) (fun z => width (f z.1 z.2.val)))
    (b : Fast (state Γ n f) (fun z => f z.1 (z.2.val+1))) :
    Fast Γ (fun x => f x (n x)) := by
  obtain ⟨r,er,tr,wr⟩ := h
  obtain ⟨q,eq,tq,_⟩ := a
  obtain ⟨p,ep,tp,wp⟩ := b
  let v (x : α) := advance (q.run (Γ.args x)) (fun j y => p.run (y::j::Γ.args x))
  have ok (x : α) (j : ℕ) (hj : j ≤ n x + 1) : v x j = f x j := by
    induction j with
    | zero => exact eq x
    | succ j ih =>
      change p.run (v x j :: j :: Γ.args x) = _
      rw [ih (by omega)]
      exact ep ⟨x,⟨j,hj⟩⟩
  have res (x : α) : (Code.loop r q p).run (Γ.args x) = f x (n x) := by
    rw [Code.run,er]; exact ok _ _ (by omega)
  refine ⟨_,res,?_,?_⟩
  · let z (x : α) (j : ℕ) := p.time (v x j::j::Γ.args x) +
        (width (n x)+width (v x j)+width (v x (j+1))+1)^2
    have e : Small (push Γ n) (fun y => z y.1 y.2.val) := by
      have g : Small (push Γ n) (fun y => p.time (f y.1 y.2.val::y.2.val::Γ.args y.1)) := tp
      have w : Small (push Γ n) (fun y => width (f y.1 (y.2.val+1))) := wp
      apply (g.add (((((wr.lift n).add size).add w).add (.num 1)).pow 2)).mono
      intro y
      unfold z
      rw [ok _ _ y.2.isLt.le,ok _ _ y.2.isLt]
    apply ((tr.add tq).add (s.scan (f:=z) e)).mono
    intro x; rw [Code.time,er]
    change _ + ∑ j ∈ range (n x), z x j ≤ _
    rw [sum_range_succ]; omega
  · obtain ⟨r,hr,w⟩ := size
    exact ⟨_,hr,fun x => w ⟨x,⟨n x,Nat.lt_succ_self _⟩⟩⟩
#print axioms Fast.loop
end PriceTime
