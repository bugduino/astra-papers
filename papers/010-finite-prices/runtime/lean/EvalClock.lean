import SampleBits

namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
variable {α : Type} {Γ : Ctx α}
  {I D J P : α → Type} [∀ x, Radix (I x)] [∀ x, Radix (D x)] [∀ x, Radix (P x)]
  {u d M : α → ℕ} {v : ∀ x, Sample (I x) (D x) (2^u x) (d x)}

/-- A test for a site, available in the original environment and inside any loop. -/
def Hit (Γ : Ctx α) (ix : ∀ x, I x → J x) (j : ∀ x, J x) : Prop :=
  ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g → ∀ i : ∀ y, I (g y),
    Fast Δ (fun y => Radix.key _ (i y)) → Test Δ (fun y => ix (g y) (i y) = j (g y))

def RowTime (Γ : Ctx α) (rows : ∀ x, D x → I x → ℕ) : Prop :=
  ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
    ∀ r : ∀ y, D (g y), Fast Δ (fun y => Radix.key _ (r y)) →
    ∀ i : ∀ y, I (g y), Fast Δ (fun y => Radix.key _ (i y)) →
      Fast Δ (fun y => rows (g y) (r y) (i y))

theorem pins [∀ x, Fintype (P x)] {q : ∀ x, P x → J x} {j : ∀ x, J x} {b : ∀ x, P x → Bool}
    (p : Domain Γ P) (h : Hit Γ q j) (bound : Fast Γ M)
    (read : ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
      ∀ i : ∀ y, P (g y), Fast Δ (fun y => Radix.key _ (i y)) →
        Fast Δ (fun y => Radix.key _ (b (g y) (i y)))) :
    Signed Γ (fun x => chargeInt (q x) (b x) (M x) (j x)) := by
  unfold chargeInt
  refine Signed.scale (p.sum _ ?_) bound
  intro β Δ g e i a
  exact (Signed.sign (f:=fun y => b (g y) (i y)) (read e i a)).mask (h e i a)

theorem eval [∀ x, Fintype (I x)] [∀ x, Fintype (D x)]
    {ix : ∀ x, I x → J x} {j : ∀ x, J x} {rows : ∀ x, D x → I x → ℕ} {pin : ∀ x, J x → ℤ}
    (h : Fast Γ (fun x => Radix.key _ (v x))) (m : Domain Γ I) (q : Domain Γ D)
    (ht : Fast Γ u) (st : Small Γ u) (hd : Fast Γ d) (sd : Small Γ d) (pos : ∀ x, 0 < d x)
    (site : Hit Γ ix j) (row : RowTime Γ rows) (lock : Signed Γ (fun x => pin x (j x))) :
    Signed Γ (fun x => integerEval (ix x) (v x) (rows x) (pin x) (j x)) := by
  have a := fields (v:=v) h m q ht st hd sd
  have t := (Fast.num 2).power ht st
  have r : Domain Γ (fun x => Fin (d x)) := ⟨hd,sd,pos⟩
  have c := t.mul ((((Fast.num 4).mul t).power hd sd).mul ((Fast.num 8).mul t))
  have sign : ∀ {β : Type} {Δ : Ctx β} {g : β → α}, Ext Γ Δ g →
      ∀ i : ∀ y, I (g y), Fast Δ (fun y => Radix.key _ (i y)) →
        Signed Δ (fun y => zsign ((v (g y)).1.2 (i y))) := by
    intro β Δ g e i key
    exact Signed.sign (f:=fun y => (v (g y)).1.2 (i y))
      (Fast.entry (v:=fun y => (v (g y)).1.2) (i:=i) (e.fast a.signs) key
        (e.fast m.length) (e.small m.bound) (.num 2))
  unfold integerEval
  dsimp only
  refine (((lock.add (q.sum _ ?_)).add (r.sum _ ?_)).add (m.sum _ ?_)).add (m.sum _ ?_)
  · intro β Δ g e z hz
    have read := Fast.entry (v:=fun y => (v (g y)).2.1) (i:=z) (e.fast a.base)
      hz (e.fast q.length) (e.small q.bound) (e.fast c)
    refine Signed.scale ((m.extend e).sum _ ?_) read
    intro γ Ξ k f i hi
    exact (Signed.ofNat (row (e.comp f) (fun w => z (k w)) (f.fast hz) i hi)).mask
      (site (e.comp f) i hi)
  · intro β Δ g e z hz
    let i := fun y => (v (g y)).1.1 (z y)
    have hi : Fast Δ (fun y => Radix.key _ (i y)) :=
      Fast.entry (v:=fun y => (v (g y)).1.1) (i:=z) (e.fast a.route)
        hz (e.fast hd) (e.small sd) (e.fast m.length)
    have ixval : Fast Δ (fun y => (z y).val) := hz
    have val := Fast.amplitudeEntry (v:=fun y => (v (g y)).2.2.1) (i:=z) (e.fast a.amps)
      ixval (e.fast ht) (e.fast hd) (e.small st) (e.small sd)
    have l : Fast Δ (fun y => level (2^u (g y)) (z y)) :=
      (e.fast t).mul ((((Fast.num 4).mul (e.fast t)).power
        ((e.fast hd).sub (ixval.add (.num 1)))
        ((e.small sd).mono fun _ => Nat.sub_le ..)).mul ((Fast.num 8).mul (e.fast t)))
    apply (((sign e i hi).mask (site e i hi)).scale (l.add val)).agree
    intro y; rw [Nat.cast_add]
  · intro β Δ g e i hi
    apply (((sign e i hi).scale ((Fast.num 4).mul (e.fast t))).mask (site e i hi)).agree
    intro y; simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  · intro β Δ g e i hi
    have read := Fast.entry (v:=fun y => (v (g y)).2.2.2) (i:=i) (e.fast a.noise)
      hi (e.fast m.length) (e.small m.bound) (e.fast t)
    apply (((Signed.ofNat (.num 1)).mask (site e i hi)).scale read).agree
    intro y; simp only [Nat.cast_one]; rfl

#print axioms pins
#print axioms eval
end
end PriceTime
