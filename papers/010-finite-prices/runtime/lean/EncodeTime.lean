import SandwichTime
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

variable {A B : Type} [Fintype A] [Radix A] [Fintype B] [Radix B]
 {U V : α → Type} [∀ x,Fintype (U x)] [∀ x,Radix (U x)] [∀ x,Radix (V x)]

lemma embedTime (d : Fit Γ U) (t : Fit Γ V) (u : FinT Γ w)
    {p : ∀ x,U x → V x} (hp : ∀ x,Function.Injective (p x))
    (h : MapT Γ p) (f : ∀ x, U x → X x → ℤ) :
    Wired Γ (fun x => embedBlock (p x) (hp x) (f x) (w x)) := by
  unfold embedBlock
  apply Wired.same
  exact ((Wired.zero (d.prod u) u).keep (d.prod u)).post (chooseTime d t u hp h)

theorem encodedTime [Nonempty J] [Nonempty A] [Nonempty B]
    (d : Fit Γ U) (t : FinT Γ n) (u : FinT Γ w) (s : Small Γ (fun x => r^(n x)))
    (a : A → J → ℤ) (b : K → A → ℤ) (c : A → B → ℤ)
    {H : ∀ x,(Fin (n x) → B) → ℤ} (h : Coeff Γ H)
    {p : ∀ x,U x → Fin (n x) → J} {q : ∀ x,V x → Fin (n x) → K}
    (l : MapT Γ p) (z : MapT Γ q)
    (hp : ∀ x,Function.Injective (p x))
    (hj : Fintype.card J ≤ r) (ha : Fintype.card A ≤ r) (hk : Fintype.card K ≤ r)
    (hb : Fintype.card B ≤ r) (hr : 0 < r)
    (M : ∀ x,V x → U x → ℤ)
    (he : ∀ x i j, Cert.kernel a b c (H x) (q x i) (p x j) = M x i j)
    (f : ∀ x,U x → X x → ℤ) :
    Wired Γ (fun x => encoded a b c (H x) (p x) (q x) (hp x) hj ha hk hr
      (M x) (he x) (f x) (w x)) := by
  let I := Fit.vec t J hj s
  let O := Fit.vec t K hk s
  have v := sandwichTime t u s a b (diagonal t s hb c h)
    (fun x => Cert.embed (p x) (f x)) hj ha hk hr
  have g := (embedTime d I u hp l f).next v (d.prod u) (I.prod u) u (tensorFit t u s)
  unfold encoded
  apply Wired.same
  exact g.post (MapT.pair u (z.comp (MapT.fst u)) (MapT.snd u))

lemma splitAt {g : ℕ} (hg : 0 < g) (d x : ℕ) (h : x < g^d) (i : Fin d) :
    (splitDigits hg d x h i).val = (x/g^i.val)%g := by
  induction d generalizing x with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simp [splitDigits]
    | succ i =>
      rw [splitDigits,Fin.cons_succ,ih,Fin.val_succ,Nat.div_div_eq_div_mul,pow_succ']
omit [∀ x,Fintype (U x)] in
lemma splitTime {g : ℕ} (hg : 0 < g) (t : FinT Γ n) (p : ∀ x, U x → ℕ)
    (h : ∀ x i, p x i < g^n x)
    (l : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y, U (g y),
      KeyT Δ i → Fast Δ (fun y => p (g y) (i y))) :
    MapT Γ (fun x i => splitDigits hg (n x) _ (h x i)) := by
  intro β Δ r e i k
  apply MapT.table _ (t.extn e) (.num _)
  intro γ Ξ m b j hj
  have u := FinT.idx (t.extn (e.comp b)) j
  apply (((b.fast (l e i k)).div ((Fast.num g).power hj u)).mod (.num g)).congr
  intro y; exact (splitAt ..).symm
lemma radixTime {g b : ℕ} (t : FinT Γ n)
    {v : ∀ x,Fin (n x) → Fin b} (h : KeyT Γ v) :
    Small Γ (fun x => g^(n x)) → FinT Γ (fun x => Cert.radix g (v x)) := by
  intro s
  apply Fit.fin
  · unfold Cert.radix
    apply t.natSum
    intro β Δ l e i k
    exact (MapT.read (v:=v) t (.num _) h e i k).mul
      ((Fast.num g).power k (FinT.idx (t.extn e) i))
  · apply (t.small.mul ((Small.num b).mul (s.add (.num 1)))).mono
    intro x; unfold Cert.radix
    apply le_trans (b:=∑ _ : Fin (n x), b * (g^(n x)+1))
    · apply sum_le_sum
      intro i _
      apply Nat.mul_le_mul (v x i).isLt.le
      by_cases hg : g = 0
      · subst g; cases i.val <;> simp
      · exact le_add_right (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hg) i.isLt.le)
    · simp

end
end PriceTime
