import WiredGroups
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

variable [∀ x,Fintype (I x)] [∀ x,Fintype (J x)] {l : α → ℕ}
lemma MapT.inject {h : ∀ x,Fintype.card (I x) ≤ Fintype.card (J x)} :
    MapT Γ (fun x => (Radix.inject (h x) : I x → J x)) := by
  intro β Δ g e i k
  apply k.congr
  intro y; exact (congrArg Fin.val ((Radix.enum (J (g y))).apply_symm_apply
    (Fin.castLE (h (g y)) (Radix.enum _ (i y))))).symm
lemma clauseEq {V : Type} [Fintype V] [Radix V] {n : ℕ} (j : Fin (n+Fintype.card V)) :
    Radix.key _ (clauseIndex V n j) = j.val := by
  rw [←sumAt j]; unfold clauseIndex
  rw [Equiv.trans_apply]
  cases finSumFinEquiv.symm j with
  | inl a => rfl
  | inr b =>
    simp only [Equiv.sumCongr_apply,Sum.map_inr,keyInr]
    exact congrArg (_ + ·) (congrArg Fin.val ((Radix.enum V).apply_symm_apply b))
theorem wiredFormula {d : ∀ x, Build.BitVec (I x) → Build.BitVec (J x)}
    {v : ∀ x,Block id (d x) (n x)} (p : Wired Γ v) (s : Fit Γ I) (hn : FinT Γ n)
    (w : FinT Γ l) (h : ∀ x,Fintype.card (I x ⊕ Fin (n x)) ≤ Fintype.card (Fin (4*l x)))
    {b : ∀ x,J x → Bool} (k : MapT Γ b) :
    Literals Γ (fun x => formula (v x) (Radix.inject (h x)) (b x)) := by
  let a := fun x => (Radix.inject (h x) : I x ⊕ Fin (n x) → Fin (4*l x))
  let t := (Fit.fixed (Γ:=Γ) (Fin 4)).times w
  have ha : MapT Γ a := MapT.inject
  have L := Wired.renamed (q:=fun x => (v x).clauses) (s.sum hn) t ha p.gate
  let r := fun x j (_ : Fin 3) => (!(b x j),a x ((v x).read j))
  have R : MapT Γ (fun x (i : J x × Fin 3) => r x i.1 i.2) :=
    (MapT.pair t ((MapT.fixed (!·)).comp k) (ha.comp p.read)).comp (MapT.fst (.fixed _))
  have m := MapT.casePair (l:=fun x i => rename (a x) ((v x).clauses i)) (r:=r) hn L R
  intro β Δ g e i hi j hj
  let z := fun y => clauseIndex (J (g y)) (n (g y)) (i y)
  have f : KeyT Δ z := hi.congr fun y => (clauseEq _).symm
  have u := m e (fun y => (z y,j y)) (combine (a:=z) (b:=j) f hj (.num _))
  exact Fast.parts (v:=fun y => formula (v (g y)) (Radix.inject (h (g y)))
    (b (g y)) (i y) (j y)) u (e.fast t.len)

end
end PriceTime
