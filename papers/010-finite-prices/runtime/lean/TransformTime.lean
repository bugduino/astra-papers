import Splice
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

lemma transformZero (u : FinT Γ w) (a : K → J → ℤ)
    (hj' : Fintype.card J ≤ r) (hk : Fintype.card K ≤ r)
    (f : ∀ x,(Fin 0 → J) → X x → ℤ) :
    Wired Γ (fun x => transformBy (w x) a hj' hk 0 (f x)) := by
  simp only [transformBy.eq_1]
  apply Wired.same
  apply Wired.weaken _ ((Fit.fixed _).prod u) (.fixed _)
    (FinT.transform (.fixed (Fin 0)) u (.num _))
  apply Wired.select
  exact MapT.pair u (MapT.const (.num _)) (MapT.snd u)
theorem transformTime [Nonempty J] (t : FinT Γ n) (u : FinT Γ w)
    (s : Small Γ (fun x => r^(n x))) (a : K → J → ℤ)
    (hj' : Fintype.card J ≤ r) (hk : Fintype.card K ≤ r) (hr : 0 < r)
    (f : ∀ x,(Fin (n x) → J) → X x → ℤ) :
    Wired Γ (fun x => transformBy (w x) a hj' hk (n x) (f x)) := by
  let v := fun x j (h : j ≤ n x) z => transformBy (w x) a hj' hk j
    (fun l => f x (graft h z l))
  let D := Fit.vec t J hj' s
  have sm {β : Type} {Δ : Ctx β} {g : β → α} (e : Ext Γ Δ g)
      (j : β → ℕ) (h : ∀ y, j y ≤ n (g y)) : Small Δ (fun y => r ^ j y) :=
    (e.small s).mono fun y => Nat.pow_le_pow_right hr (h y)
  have p := climb t (fun x j h => Radix.key _ (fun z => imageOf (v x j h z))) (by
    apply storeAll (a:=fun x => v x 0 (Nat.zero_le _)) ((Fit.fixed _).prod u)
      ((Fit.fixed _).prod u) D (FinT.transform (.fixed (Fin 0)) u (.num _))
    intro β Δ g e i ki; exact transformZero (u.extn e) _ _ _ _) (by
    intro β Δ g e j h hj
    have b := sm e j hj
    let l := u.extn e
    exact imageBound (fun y => v (g y) (j y) (hj y)) ((Fit.vec h J hj' b).prod l)
      ((Fit.vec h K hk b).prod l) (D.extn e) (FinT.transform h l b)) (by
    intro β Δ g e j h hj
    intro old
    have b := sm e j (fun y => (hj y).le)
    have c := sm e (fun y => j y+1) hj
    let l := u.extn e
    let h1 := h.plus (.fixed (Fin 1))
    apply storeAll (a:=fun y => v (g y) (j y+1) (hj y)) ((Fit.vec h1 J hj' c).prod l)
      ((Fit.vec h1 K hk c).prod l) (D.extn e) (FinT.transform h1 l c)
    intro γ Ξ k d z hz
    apply transformStep (h.extn d) (l.extn d) (d.small b)
    intro δ Ω o b' i hi
    let i0 := d.comp b'
    have hpatch := patchTime (t.extn (e.comp i0)) (z:=fun y => z (o y)) (b'.fast hz)
      (i0.fast ((e.fast t.val).sub h1.len)) (u:=i) hi
    have hh (y : δ) (l : Fin (j (k (o y))) → J) := graft_step (hj (k (o y))) (z (o y)) (i y) l
    let base := fun y : δ => g (k (o y))
    let lhs := fun y : δ => fun l : Fin (j (k (o y))) → J => f (base y)
      (graft (hj (k (o y))) (z (o y)) (Fin.cons (i y) l))
    let rhs := fun y : δ => v (base y) (j (k (o y))) (hj (k (o y))).le
    let T := fun (F : ∀ y, (Fin (j (k (o y))) → J) → X (base y) → ℤ) =>
      Wired Ω (fun y => transformBy (w (base y)) a hj' hk (j (k (o y))) (F y))
    change T lhs
    have e0 : lhs = (fun y l => f (base y) (graft (hj (k (o y))).le
        (patchAt (z (o y)) (n (base y) - (j (k (o y))+1)) (i y)) l)) :=
      funext fun y => funext fun l => congrArg (f _) (hh y l)
    rw [e0]
    exact loadOne (fun y => v (g y) (j y) (hj y).le) ((Fit.vec h J hj' b).prod l)
      ((Fit.vec h K hk b).prod l) (D.extn e) (FinT.transform h l b) old i0 _ hpatch)
  have eq := loadOne (fun x => v x (n x) le_rfl) (D.prod u) ((Fit.vec t K hk s).prod u)
    D (FinT.transform t u s) p (g:=id) ⟨fun h => h,fun h => h⟩ _ (defaultWord (J:=J) t)
  have h0 (x : α) (l : Fin (n x) → J) :=
    graft_end (fun _ => Classical.arbitrary J) l
  let y := fun x l => f x (graft (le_refl (n x)) (fun _ => Classical.arbitrary J) l)
  have he : y = f := funext fun x => funext fun l => congrArg (f x) (h0 x l)
  let T := fun (F : ∀ x,(Fin (n x) → J) → X x → ℤ) =>
      Wired Γ (fun x => transformBy (w x) a hj' hk (n x) (F x))
  exact (congrArg T he).mp eq

end
end PriceTime
