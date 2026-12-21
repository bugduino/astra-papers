import FixedTensor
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

lemma tensorFit (t : FinT Γ n) (u : FinT Γ w) (s : Small Γ (fun x => r^(n x))) :
    FinT Γ (fun x => Cert.tensorCost (n x) r (w x)) :=
  ((((Fit.fixed (Fin 2)).times t).plus (.fixed (Fin 1))).times
    (Fit.fin ((Fast.num r).power t.val t.small) s)).times (sumFit u (.fixed _))
theorem sandwichTime [Nonempty J] [Nonempty A] (t : FinT Γ n) (u : FinT Γ w)
    (s : Small Γ (fun x => r^(n x))) (a : A → J → ℤ) (b : K → A → ℤ)
    {q : ∀ x,(Fin (n x) → A) → ℤ} (hq : Coeff Γ q)
    (f : ∀ x,(Fin (n x) → J) → X x → ℤ)
    (hj : Fintype.card J ≤ r) (ha : Fintype.card A ≤ r) (hk : Fintype.card K ≤ r) (hr : 0 < r) :
    Wired Γ (fun x => sandwich (w x) a b (q x) (f x) hj ha hk hr) := by
  let D := Fit.vec t A ha s
  let I := (Fit.vec t J hj s).prod u
  let M := D.prod u
  let c := FinT.transform t u s
  let d := sumFit u (Fit.fixed (Fin r))
  let p := (fitCard D).times d
  unfold Build.sandwich
  apply Wired.weaken _ I ((c.plus p).plus c) (tensorFit t u s)
  apply Wired.next _ (transformTime t u s b ha hk hr (fun x i y => q x i * Cert.transform a (f x) i y)) I M (c.plus p) c
  apply Wired.next (transformTime t u s a hj ha hr f) _ I M c p
  apply Wired.batch M u D d
  intro β Δ g e i h
  let v := u.extn e
  apply Wired.weaken _ (M.extn e) (scaleFit v v) (d.extn e)
  apply Wired.inputs (mulTime v _ (hq e i h)) _ v (M.extn e) (scaleFit v v)
  exact MapT.pair v (MapT.const h) MapT.idn

lemma diagonal [Nonempty B] (t : FinT Γ n)
    (s : Small Γ (fun x => r^(n x))) (hb : Fintype.card B ≤ r)
    (c : A → B → ℤ) {H : ∀ x,(Fin (n x) → B) → ℤ} (h : Coeff Γ H) :
    Coeff Γ (fun x l => ∑ i, Cert.ten (n x) c l i * H x i) := by
  let d := Fit.vec t B hb s
  have v : Domain Γ (fun x => Fin (n x) → B) :=
    ⟨d.len,d.bd,fun x => by rw [rsize]; exact Fintype.card_pos⟩
  intro β Δ g e i k
  apply (v.extend e).sum
  intro γ Ξ r q j hj
  exact (tenTime c (t.extn (e.comp q)) (y:=fun z => i (r z)) (z:=j) (q.fast k) hj).prod2
    (h (e.comp q) j hj)

lemma chooseTime {p : ∀ x,U x → V x} (d : Fit Γ U) (_t : Fit Γ V) (w0 : FinT Γ w)
    (hp : ∀ x,Function.Injective (p x)) (h : MapT Γ p) :
    MapT Γ (fun x (z : V x × Fin (w x)) => if a : ∃ i,p x i = z.1 then
      (Sum.inl (a.choose,z.2) : U x × Fin (w x) ⊕ Fin (w x)) else .inr z.2) := by
  intro β Δ g e i k
  have l := Fast.parts (v:=i) k (e.fast w0.len)
  let v := fun y => (i y).1
  let q := fun y j => p (g y) j = v y
  let sc := fun y j => if q y j then 1 else 0
  have check {γ : Type} {Ξ : Ctx γ} {r : γ → β} (b : Ext Δ Ξ r) (j : ∀ z,U (g (r z)))
      (hj : KeyT Ξ j) : Test Ξ (fun z => q (r z) (j z)) :=
    ((h (e.comp b) j hj).eq (b.fast l.1)).iff fun _ => (Radix.inj _).eq_iff
  have cnt := (d.extn e).natSum sc (fun _ _ _ b j hj => check b j hj)
  have pick := (d.extn e).natSum (fun y j => sc y j * Radix.key _ j)
    (fun _ _ _ b j hj => Fast.mul (check b j hj) hj)
  have a1 := l.2.add ((e.fast w0.len).mul pick)
  have a2 := (e.fast (d.prod w0).len).add l.2
  apply (((Fast.num 0).lt cnt).select a1 a2).congr
  intro y; dsimp only [sc,q,v]
  by_cases a : ∃ j,p (g y) j = (i y).1
  · have eq (j) : p (g y) j = (i y).1 ↔ j = a.choose :=
      (congrArg (p (g y) j = ·) a.choose_spec.symm).to_iff.trans (hp _).eq_iff
    rw [dif_pos a,keyInl]
    generalize a.choose = z at eq ⊢
    simp only [eq,ite_mul,zero_mul,one_mul,sum_ite_eq',mem_univ,if_true,Nat.zero_lt_one]
    rfl
  · rw [dif_neg a,keyInr]
    push_neg at a
    simp only [a,if_false,zero_mul,sum_const_zero,lt_self_iff_false]

end
end PriceTime
