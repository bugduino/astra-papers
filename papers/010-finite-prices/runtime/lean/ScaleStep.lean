import AdderTime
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

lemma Signed.residue {z : α → ℤ} (h : Signed Γ z) (u : Fast Γ n) (p : ∀ x, 0 < n x) :
    Fast Γ (fun x => (z x % (n x:ℤ)).toNat) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  apply ((((ha.mod u).add u).sub (hb.mod u)).mod u).congr
  intro x
  have t := Nat.mod_lt (b x) (p x)
  rw [←e,Int.sub_emod,←Int.ofNat_emod,←Int.ofNat_emod]
  have eq : ((a x % n x + n x - b x % n x : ℕ) : ℤ) - ↑(n x) =
      ↑(a x % n x) - ↑(b x % n x) := by omega
  rw [←eq,Int.emod_sub_cancel,←Int.ofNat_emod,Int.toNat_natCast]

lemma scaleFit (t : FinT Γ n) (s : FinT Γ m) :
    FinT Γ (fun x => n x + m x * (2*(1+40*n x))) :=
  t.plus (s.times ((Fit.fixed (Fin 2)).times (addFit t)))

lemma scaleStep (t : FinT Γ n) (s : FinT Γ m) (a : ∀ x,X x → ℤ)
    (z : α → ℤ) (p : ∀ x, 0 ≤ z x) (h : ∀ x, z x < 2^(m x+1))
    (q : Test Γ (fun x => z x % 2 = 0))
    (ih : Wired Γ (fun x => partialScale (a x) (n x) (m x) (z x/2)
      (by have := p x; omega) (by have := h x; rw [pow_succ] at this; omega))) :
    Fast Γ (fun x => snap (partialScale (a x) (n x) (m x+1) (z x) (p x) (h x))) := by
  let P := fun x => z x % 2 = 0
  let d := scaleFit t s
  let r := scaleFit t (s.plus (.fixed (Fin 1)))
  let B := fun x y => z x/2 * a x y
  have dbl := ih.next
    (addAtTime (f:=fun x => digits (n x) (B x)) (hu:=fun _ _ => rfl) (hv:=fun _ _ => rfl)
    t t B B MapT.idn MapT.idn) t t d (addFit t)
  let l := d.plus (addFit t)
  apply q.branch
  · have e := Ext.only Γ P
    simp only [partialScale.eq_2,(show ∀ x : Subtype P, z x.val % 2 = 0 from fun x => x.property)]
    apply Wired.save _ (t.extn e) (t.extn e) (r.extn e)
    apply Wired.same
    exact (dbl.extn e).weaken (t.extn e) (l.extn e) (r.extn e)
    · intros; rfl
    · intro x y
      have hh : z x.val % 2 = 0 := x.property
      unfold Build.digits
      funext i; apply congrArg; dsimp only
      rw [←add_mul,show z x.val/2+z x.val/2 = z x.val by omega]
  · let Q := fun x => ¬ P x
    have e := Ext.only Γ Q
    simp only [partialScale.eq_2,(show ∀ x : Subtype Q, ¬z x.val % 2 = 0 from fun x => x.property)]
    apply Wired.save _ (t.extn e) (t.extn e) (r.extn e)
    apply Wired.same
    apply Wired.weaken _ (t.extn e) ((l.plus (addFit t)).extn e) (r.extn e)
    apply Wired.next ((dbl.keep t).extn e) _ (t.extn e) ((t.sum t).extn e)
      (l.extn e) ((addFit t).extn e)
    exact addAtTime ((t.sum t).extn e) (t.extn e) _ _ (MapT.right (t.extn e)) MapT.left
    · intros; rfl
    · intro x y
      have hh : ¬z x.val % 2 = 0 := x.property
      unfold Build.digits
      funext i; apply congrArg; dsimp only
      rw [←add_mul,←add_one_mul,show z x.val/2+z x.val/2+1 = z x.val by omega]

end
end PriceTime
