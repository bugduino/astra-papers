import BankView
import FoldFour
namespace Astra.Finite
noncomputable section
open Classical Finset CNF Cert
variable {I Q : Type} [Fintype I] [Fintype Q] {t k b a w h g ell z e u l R d D L W : ℕ}

abbrev Prefix (Q : Type) (l b a w : ℕ) := (Q × Fin 15) ⊕ (Row l b a × Fin w)
def mixed (G : Groups I Q) (p : Routes I l t) (v : Fields l k t b a)
    (D W : ℕ) (x : I → Bool) : Prefix Q l b a W → Bool :=
  Sum.elim (binWire G x) (fun j => digitAt j.2.val
    (multiplier 256 ^ D * viewSum p v x j.1))

theorem mixed_agree (G : Groups I Q) (cap : ∀ i, (G i).card ≤ 16384)
    (p : Routes I l t) (v : Fields l k t b a)
    (wide : t*(2*k)*(2*t^100)^4 < 2^w)
    (exactness : multiplier 256 ^ D * 2^w ≤ (2:ℤ)^W)
    (x y : I → Bool) :
    mixed G p v D W x = mixed G p v D W y ↔
      (joined G cap p v wide).report x = (joined G cap p v wide).report y := by
  let M := multiplier 256 ^ D
  have pm : 0 < M := pow_pos (multiplier_pos _) _
  have small (z) (j) : viewSum p v z j < 2^w := (matrix_bound _ _ _).trans_lt wide
  have up (z) (j) : M * viewSum p v z j < (2:ℤ)^W :=
    (mul_lt_mul_of_pos_left (show (viewSum p v z j : ℤ) < 2^w by exact_mod_cast small z j)
      pm).trans_le exactness
  constructor
  · intro eq
    have group := (bin_agree G cap x y).mp (funext fun i => congrFun eq (.inl i))
    have same (j) : viewSum p v x j = viewSum p v y j := by
      have hh := low_inj (w:=W) (mul_nonneg pm.le (Int.natCast_nonneg _))
        (mul_nonneg pm.le (Int.natCast_nonneg _)) (up x j) (up y j)
        (fun i hi => congrFun eq (.inr (j,⟨i,hi⟩)))
      exact_mod_cast mul_left_cancel₀ pm.ne' hh
    funext j
    cases j with
    | inl i => exact congrFun group i
    | inr i => simp only [joined,combineData,viewData,Sum.elim_inr,same]
  · intro eq
    have group := (bin_agree G cap x y).mpr (funext fun i => congrFun eq (.inl i))
    funext j
    cases j with
    | inl i => exact congrFun group i
    | inr i =>
      have same := pack_inj (small x i.1) (small y i.1)
        (funext fun j => congrFun eq (.inr (i.1,j)))
      simp only [mixed,Sum.elim_inr,same]

theorem mixed_cost (G : Groups I Q) (cap : ∀ i, (G i).card ≤ 16384)
    (p : Routes I l t) (v : Ternary.Batch l k t b a d) (W : ℕ)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D) :
    Proves (Inputs I) (Signal (mixed G p v.data D W))
      (Fintype.card Q*groupCost + Ternary.batchCost l k t b d D W) := by
  have h1 := report_groups G cap
  have h2 := Ternary.final_cost W v (fun j i => input (p j i))
    (P:=Inputs I) (fun _ _ h _ _ => h _) ht hb
  refine (h1.join h2).post ?_
  intro x e _ h i
  cases i with
  | inl j => exact h.1 j
  | inr j =>
    have he := h.2 j.1.1 j.1.2 j.2.val j.2.isLt
    have eq (z : I → Bool) : Ternary.finalV D v (fun u i => input (p u i))
        j.1.1 j.1.2 z = multiplier 256 ^ D * viewSum p v.data z j.1 :=
      Ternary.final_value _ _ _ _ _ _
    simp only [eq] at he
    exact he

def bankClauses (q l k t b a d D W : ℕ) := q*groupCost + Ternary.batchCost l k t b d D W +
    (q*15 + b*(l*a)*W)

theorem bank_transfer (G : Groups I Q) (cap : ∀ i, (G i).card ≤ 16384)
    (p : Routes I l t) (v : Ternary.Batch l k t b a d)
    (ht : t ≤ 256^D) (hb : b*(2*k) ≤ 256^D)
    (wide : t*(2*k)*(2*t^100)^4 < 2^w)
    (exactness : multiplier 256 ^ D * 2^w ≤ (2:ℤ)^W)
    (hp : 0 < L)
    (hn : Fintype.card I + 3*bankClauses (Fintype.card Q) l k t b a d D W ≤ 4*L)
    (hl : need L (bankClauses (Fintype.card Q) l k t b a d D W) ≤ L) :
    Nonempty (FiberMap I (Fin (5*L+1)) (Fix L) (Prefix Q l b a w → Bool)
      (flagged L) (joined G cap p v.data wide).report) := by
  refine cert_transfer _ _ (mixed_cost G cap p v W ht hb)
    (mixed_agree G cap p v.data wide exactness) hp ?_ ?_
  · simpa only [bankClauses,Prefix,Row,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] using hn
  · simpa only [bankClauses,Prefix,Row,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] using hl
#print axioms bank_transfer
end
end Astra.Finite
