import ForkClock
namespace PriceTime.Plan
noncomputable section
set_option maxHeartbeats 420000
variable {α : Type} {Γ : Ctx α} {n : α → ℕ} {X : ℕ → Type} {P : Plan X}

theorem indexSmall (P : Plan X) : Small P.outer (fun z => z.1) :=
  (Small.size _).mono fun _ => Nat.lt_two_pow_self.le

theorem Checks.launch (q : P.Checks) (x : ∀ a, X (n a)) (u : Fast Γ n)
    (s : Small Γ (fun y => 2^n y)) (v : Fast Γ (fun y => P.key _ (x y)))
    (out : Small Γ (fun y => width (P.key _ (P.act _ (x y))))) :
    Fast Γ (fun y => P.key _ (P.act _ (x y))) := by
  obtain ⟨hl,⟨a,ea,ta,_⟩,⟨b,eb,tb,_⟩,⟨c,ec,tc,_⟩,⟨d,ed,td,_⟩,⟨j,ej,tj,wj⟩⟩ := q
  let g := ForkOps.mk a.run b.run c.run d.run j.run
  let z := ForkOps.mk a.time b.time c.time d.time j.time
  have p : P.Programs g := ⟨ea,eb,ec,ed,ej⟩
  have h : Small P.outer (P.charge z) := by
    have tw : Small P.outer (fun y => width (P.output y)) := wj
    have tot := ((((ta.add tb).add tc).add td).add tj)
    exact tot.add ((((((indexSmall P).add (.num 1)).widths.add hl).add tw).add (.num 1)).pow 2)
  obtain ⟨f,hf,cap⟩ := p.boundTime h
  obtain ⟨k,ek,tk,_⟩ := u
  obtain ⟨l,el,tl,_⟩ := v
  refine ⟨.fork k l a b c d j,?_,?_,out⟩
  · intro y; rw [Code.run,ek,el]; exact p.correct _ _
  · apply ((tk.add tl).add (s.poly hf)).mono
    intro y
    rw [Code.time,ek,el]
    exact Nat.add_le_add_left (cap _ _) _
#print axioms Checks.launch
end
end PriceTime.Plan
