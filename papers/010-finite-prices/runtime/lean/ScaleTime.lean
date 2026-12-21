import ScaleStep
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

lemma scale_eq {Y : Type} (a : Y → ℤ) (w d : ℕ) {z u : ℤ}
    {h : 0 ≤ z} {p : 0 ≤ u} {r : z < 2^d} {s : u < 2^d} (e : z = u) :
    snap (partialScale a w d z h r) = snap (partialScale a w d u p s) := by subst u; rfl

theorem scaleTime (t : FinT Γ n) (a : ∀ x,X x → ℤ) (z : α → ℤ)
    (p : ∀ x, 0 ≤ z x) (h : ∀ x, z x < 2^(n x))
    (q : Fast Γ (fun x => (z x).toNat)) :
    Wired Γ (fun x => partialScale (a x) (n x) (n x) (z x) (p x) (h x)) := by
  let k := fun x j => (z x).toNat / 2^(n x-j)
  have bd x j (hj : j ≤ n x) : (k x j : ℤ) < 2^j := by
    have hu : (z x).toNat < 2^(n x) := by
      have e : ((z x).toNat : ℤ) < 2^(n x) := by rw [Int.toNat_of_nonneg (p x)]; exact h x
      exact_mod_cast e
    have hv : k x j < 2^j := by
      dsimp only [k]
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rwa [←pow_add,Nat.add_sub_of_le hj]
    exact_mod_cast hv
  have step x j (hj : j < n x) : (k x j : ℤ) = ↑(k x (j+1))/2 := by
    have e : k x j = k x (j+1) / 2 := by
      dsimp only [k]
      rw [Nat.div_div_eq_div_mul,←pow_succ,show n x-(j+1)+1 = n x-j by omega]
    rw [e,Int.ofNat_ediv]; rfl
  have u := climb t (fun x j hj => snap (partialScale (a x) (n x) j (k x j)
    (by positivity) (bd x j hj))) (by
      apply Wired.save _ t t (scaleFit t (.fixed _))
      simp only [partialScale.eq_1]
      apply Wired.same
      exact (Wired.zero t t).weaken t t (scaleFit t (.fixed _))) (by
      intro β Δ g e j f hj
      exact Wired.bound _ (t.extn e) (t.extn e) (scaleFit (t.extn e) f)) (by
      intro β Δ g e j f hj old
      let d := t.extn e
      have m : Fast Δ (fun y => k (g y) (j y+1)) :=
        (e.fast q).div ((Fast.num 2).power ((e.fast t.val).sub (f.val.add (.num 1)))
          ((e.small t.small).mono fun _ => Nat.sub_le ..))
      apply scaleStep d f _ _ (fun _ => by positivity) (fun y => bd _ _ (hj y))
      · apply ((m.mod (.num 2)).eq (.num 0)).iff
        intro y; exact_mod_cast Iff.rfl
      · apply Wired.load _ d d (scaleFit d f)
        apply old.congr
        intro y; exact scale_eq _ _ _ (step _ _ (hj y)))
  apply Wired.load _ t t (scaleFit t t)
  exact u.congr fun x => scale_eq _ _ _ (by simp [k,Int.toNat_of_nonneg (p x)])
theorem mulTime (t : FinT Γ n) (a : ∀ x,X x → ℤ) {z : α → ℤ} (q : Signed Γ z) :
    Wired Γ (fun x => mulBy (a x) (n x) (z x)) := by
  unfold mulBy
  apply Wired.same
  apply scaleTime t
  have s := q.residue ((Fast.num 2).power t.val t.small) (fun _ => by positivity)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using s

end
end PriceTime
