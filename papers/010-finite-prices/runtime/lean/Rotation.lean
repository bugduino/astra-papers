import WalkClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

variable {α β : Type} {Γ : Ctx α} {Δ : Ctx β} {g : β → α}
  {I : α → Type} [∀ x, Radix (I x)] {P Q : Type} [Radix P] [Radix Q]

def Rot (Γ : Ctx α) {I : α → Type} [∀ x, Radix (I x)] {P : Type} [Radix P]
    (G : ∀ x, Net (I x) P) : Prop :=
  ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g →
    ∀ (i : ∀ y, I (g y)) (p : β → P), Fast Δ (fun y => Radix.key _ (i y)) →
      Fast Δ (fun y => Radix.key _ (p y)) →
      Fast Δ (fun y => Radix.key _ (G (g y) (i y,p y)).1) ∧
      Fast Δ (fun y => Radix.key _ (G (g y) (i y,p y)).2)

variable {G : ∀ x, Net (I x) P}

theorem Rot.lookup (d : Domain Γ (fun x => I x × P))
    (h : Fast Γ (fun x => Radix.key _ (fun z => G x z))) : Rot Γ G := by
  intro β Δ g e i p a b
  have t := Fast.entry (v:=fun y => fun z => G (g y) z) (i:=fun y => (i y,p y)) (e.fast h)
    (combine (a:=i) (b:=p) a b (.num _)) (e.fast d.length) (e.small d.bound) (e.fast d.length)
  exact Fast.parts (v:=fun y => G (g y) (i y,p y)) t (.num _)

theorem Rot.table [∀ x, Fintype (I x)] [Fintype P]
    (h : Rot Γ G) (d : Domain Γ (fun x => I x × P)) :
    Fast Γ (fun x => Radix.key _ (fun z => G x z)) := by
  apply d.tabulate _ d.length
  intro β Δ g e z hz
  have r := Fast.parts (v:=z) hz (.num _)
  have t := h e (fun y => (z y).1) (fun y => (z y).2) r.1 r.2
  exact combine (a:=fun y => (G (g y) (z y)).1) (b:=fun y => (G (g y) (z y)).2) t.1 t.2 (.num _)

theorem Rot.chain {H : ∀ x, Net (I x) Q} (h : Rot Γ G) (f : Rot Γ H) :
    Rot Γ (fun x => Walk.chain (G x) (H x)) := by
  intro β Δ g e i p a b
  have r := Fast.parts (v:=p) b (.num _)
  have v := h e i (fun y => (p y).1) a r.1
  have u := f e (fun y => (G (g y) (i y,(p y).1)).1) (fun y => (p y).2) v.1 r.2
  exact ⟨u.1,combine (a:=fun y => (G (g y) (i y,(p y).1)).2)
    (b:=fun y => (H (g y) ((G (g y) (i y,(p y).1)).1,(p y).2)).2) v.2 u.2 (.num _)⟩

theorem Rot.rename (h : Rot Γ G) (w : Q ≃ P) : Rot Γ (fun x => Walk.rename (G x) w) := by
  intro β Δ g e i p a b
  have v := h e i (fun y => w (p y)) a (fixedMap w (a:=p) b)
  exact ⟨v.1,fixedMap w.symm (a:=fun y => (G (g y) (i y,w (p y))).2) v.2⟩

theorem Rot.zig (h : Rot Γ G) (H : Net P Q) :
    Rot Γ (fun x => Walk.zig (G x) H) := by
  have hl : Rot Γ (fun x => Walk.lift (I x) H) := by
    intro β Δ g e i p a b
    have r := Fast.parts (v:=i) a (.num _)
    have m := combine (a:=fun y => (i y).2) (b:=p) r.2 b (.num _)
    have t := fixedMap H (a:=fun y => ((i y).2,p y)) m
    have u := Fast.parts (v:=fun y => H ((i y).2,p y)) t (.num _)
    exact ⟨combine (a:=fun y => (i y).1) (b:=fun y => (H ((i y).2,p y)).1) r.1 u.1 (.num _),u.2⟩
  have hv : Rot Γ (fun x => Walk.via (G x) H) := by
    intro β Δ g e i p a b
    have m := hl e i p a b
    let j := fun y => (Walk.lift (I (g y)) H (i y,p y)).1
    have r := Fast.parts (v:=j) m.1 (.num _)
    have u := h e (fun y => (j y).1) (fun y => (j y).2) r.1 r.2
    exact ⟨combine (a:=fun y => (G (g y) (j y)).1) (b:=fun y => (G (g y) (j y)).2)
      u.1 u.2 (.num _),m.2⟩
  exact hv.chain hl

theorem Rot.power (h : Rot Γ G) (n : ℕ) : Rot Γ (fun x => Walk.walks (G x) n) := by
  induction n with
  | zero =>
    simp only [Walk.walks]
    intro β Δ g e i p a b; exact ⟨a,b⟩
  | succ n ih =>
    simp only [Walk.walks]
    exact (ih.chain h).rename (Walk.split _ n)
#print axioms Rot.power
#print axioms Rot.zig
end
end PriceTime
