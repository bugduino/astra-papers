import TransformTime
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

lemma Signed.prod2 {u v : α → ℤ} (h : Signed Γ u) (k : Signed Γ v) :
    Signed Γ (fun x => u x*v x) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  obtain ⟨c,d,hc,hd,q⟩ := k
  refine ⟨_,_,(ha.mul hc).add (hb.mul hd),(ha.mul hd).add (hb.mul hc),?_⟩
  intro x; dsimp only; rw [←e,←q]; push_cast; ring
omit [Fintype J] [Radix J] in
lemma Signed.fixedProduct (s : Finset J) (f : α → J → ℤ)
    (h : ∀ j, Signed Γ (fun x => f x j)) : Signed Γ (fun x => ∏ i ∈ s, f x i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact scFix
  | @insert j s hj ih => simp only [prod_insert hj]; exact (h j).prod2 ih
lemma Signed.powFixed (z : ℤ) (p : FinT Γ n) :
    Signed Γ (fun x => z^(n x)) := by
  have b := Signed.ofNat ((Fast.num (z^2).toNat).power (p.val.div (.num 2))
    (p.small.mono fun _ => Nat.div_le_self ..))
  have a : Signed Γ (fun x => z ^ (n x % 2)) := by
    have h := p.val.mod (.num 2)
    apply (fixedSigned (fun j : Fin 2 => z^j.val)
      (a:=fun x => ⟨n x%2,Nat.mod_lt _ (by decide)⟩) h).agree
    intro x; rfl
  apply (a.prod2 b).agree
  intro x
  rw [Int.natCast_pow,Int.toNat_of_nonneg (sq_nonneg _),←pow_mul,←pow_add,Nat.mod_add_div]

lemma Fit.natSum [∀ x,Fintype (X x)] [∀ x,Radix (X x)] (d : Fit Γ X)
    (f : ∀ x,X x → ℕ)
    (q : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g → ∀ i : ∀ y, X (g y),
      KeyT Δ i → Fast Δ (fun y => f (g y) (i y))) : Fast Γ (fun x => ∑ i, f x i) := by
  apply (d.len.eq (.num 0)).branch
  · apply (Fast.num 0).congr
    intro x; have hn := x.property
    rw [rsize] at hn
    letI := Fintype.card_eq_zero_iff.mp hn
    rw [sum_of_isEmpty]
  · have e := Ext.only Γ (fun x => Radix.size (X x) ≠ 0)
    have t : Domain _ (fun x : {x // Radix.size (X x) ≠ 0} => X x.val) :=
      ⟨e.fast d.len,e.small d.bd,fun x => Nat.pos_of_ne_zero x.property⟩
    exact t.natSum (fun x => f x.val) (fun a => q (e.comp a))
lemma tenTime (a : K → J → ℤ) (t : FinT Γ n)
    {y : ∀ x,Fin (n x) → K} {z : ∀ x,Fin (n x) → J} (u : KeyT Γ y) (v : KeyT Γ z) :
    Signed Γ (fun x => Cert.ten (n x) a (y x) (z x)) := by
  let f := fun x j => (y x j,z x j)
  let c := fun x (k : K × J) => (univ.filter (fun j => f x j = k)).card
  have h (k : K × J) : FinT Γ (fun x => c x k) := by
    apply Fit.fin
    · simp only [c,card_filter]
      apply t.natSum
      intro β Δ g e i b
      have m := combine (a:=fun l => y (g l) (i l)) (b:=fun l => z (g l) (i l))
        (MapT.read (v:=y) t (.num _) u e i b) (MapT.read (v:=z) t (.num _) v e i b) (.num _)
      apply ((m.eq (.num (Radix.key _ k))).select (.num 1) (.num 0)).congr
      intro l; dsimp only [f]
      simp only [(Radix.inj _).eq_iff]
    · apply t.small.mono
      intro x; exact (card_filter_le _ _).trans (by simp)
  apply (Signed.fixedProduct univ (fun x k => a k.1 k.2 ^ c x k)
    (fun k => Signed.powFixed _ (h k))).agree
  intro x
  have e := prod_fiberwise_of_maps_to' (s:=univ) (t:=univ) (g:=f x)
    (fun _ _ => mem_univ _) (fun k => a k.1 k.2)
  simpa only [prod_const,c,f,Cert.ten] using e

end
end PriceTime
