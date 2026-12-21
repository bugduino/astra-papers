import MemberClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {m n a b l : α → ℕ}

open Astra.CNF
lemma sumAt {m n : ℕ} (j : Fin (m+n)) : Radix.key _ (finSumFinEquiv.symm j) = j.val := by
  obtain ⟨i,rfl⟩ := (@finSumFinEquiv m n).surjective j
  rw [Equiv.symm_apply_apply]
  cases i with
  | inl a => rw [keyInl,finSumFinEquiv_apply_left]; rfl
  | inr b => rw [keyInr,finSumFinEquiv_apply_right]; rfl

lemma prodAt {m n : ℕ} (j : Fin (m*n)) : Radix.key _ (finProdFinEquiv.symm j) = j.val := by
  obtain ⟨i,rfl⟩ := (@finProdFinEquiv m n).surjective j
  rw [Equiv.symm_apply_apply]; rfl

lemma Read.cat {v : ∀ x, Bits (m x)} {w : ∀ x, Bits (n x)}
    (d : Domain Γ (fun x => Fin (m x))) (h : Domain Γ (fun x => Fin (n x)))
    (rv : Read Γ v) (rw' : Read Γ w) :
    Read Γ (fun x => Sum.elim (v x) (w x) ∘ finSumFinEquiv.symm) := by
  intro β Δ g e j k
  exact casesTime (d.extend e) (h.extend e) (fun y => finSumFinEquiv.symm (j y))
    (k.congr fun y => (sumAt _).symm)
    (fun y u => Radix.key _ (Sum.elim (v (g y)) (w (g y)) u))
    (fun i r => rv e i r) (fun i r => rw' e i r)

lemma Read.many {v : ∀ x, Fin (m x) → Bits (n x)} (u : Fast Γ n)
    (q : ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g →
      ∀ i : ∀ y, Fin (m (g y)), Fast Δ (fun y => (i y).val) →
        Read Δ (fun y => v (g y) (i y))) :
    Read Γ (fun x j => v x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) := by
  intro β Δ g e j k
  have b := Fast.parts (v:=fun y => finProdFinEquiv.symm (j y))
    (k.congr fun _ => (prodAt _).symm) (e.fast u)
  have f : Ext Δ Δ id := ⟨fun h => h,fun h => h⟩
  exact q e (fun y => (finProdFinEquiv.symm (j y)).1) b.1 f
    (fun y => (finProdFinEquiv.symm (j y)).2) b.2

lemma writeMSB {j : ∀ x, Fin (2^n x)} (h : Domain Γ (fun x => Fin (n x)))
    (k : Fast Γ (fun x => (j x).val)) :
    Read Γ (fun x => (msb (n x)).put (j x)) := by
  intro β Δ g e i r
  have s : Fast Δ (fun y => (i y).rev.val) := ((((e.fast h.length).sub (.num 1)).sub r).congr
    (by intro y; change n (g y) - 1 - (i y).val = (i y).rev.val; simp [Fin.rev]; omega))
  exact (e.fast k).bit s ((e.small h.bound).mono fun y => (i y).rev.isLt.le)

lemma Read.pad {v : ∀ x, Bits (m x)} {w : ∀ x, Bits (n x)}
    (d : Domain Γ (fun x => Fin (m x))) (h : Domain Γ (fun x => Fin (n x)))
    (rv : Read Γ v) (rw' : Read Γ w) (l : α → ℕ) :
    Read Γ (fun x => CNF.join (l x) (v x) (w x)) := by
  intro β Δ g e j k
  have u := rv e (fun y => ⟨_,Nat.mod_lt (j y).val (d.pos (g y))⟩) (k.mod (e.fast d.length))
  have a := k.sub (e.fast d.length)
  have r := rw' e (fun y => ⟨_,Nat.mod_lt ((j y).val-m (g y)) (h.pos (g y))⟩) (a.mod (e.fast h.length))
  apply ((k.lt (e.fast d.length)).select u
    ((a.lt (e.fast h.length)).select r (.num (Radix.key _ false)))).congr
  intro y
  by_cases f : (j y).val < m (g y)
  · simp only [finSize,if_pos f,CNF.join,dif_pos f,Nat.mod_eq_of_lt f]
  by_cases p : (j y).val-m (g y) < n (g y)
  · simp only [finSize,if_neg f,if_pos p,CNF.join,dif_neg f,dif_pos p,Nat.mod_eq_of_lt p]
  · simp only [finSize,if_neg f,if_neg p,CNF.join,dif_neg f,dif_neg p]

end
end PriceTime
