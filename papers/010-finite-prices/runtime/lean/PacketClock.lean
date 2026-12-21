import SumClock
namespace PriceTime
open Astra Astra.Walk Astra.Finite Finset Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
set_option exponentiation.threshold 16000
variable {α : Type} {Γ : Ctx α} {m n a b l : α → ℕ}

def Read (Γ : Ctx α) (w : ∀ x, Bits (m x)) : Prop :=
  ∀ ⦃β : Type⦄ ⦃Δ : Ctx β⦄ ⦃g : β → α⦄, Ext Γ Δ g →
    ∀ j : ∀ y, Fin (m (g y)), Fast Δ (fun y => (j y).val) →
    Fast Δ (fun y => Radix.key _ (w (g y) (j y)))

variable {w : ∀ x, Bits (m x)}
theorem Read.extend {β : Type} {Δ : Ctx β} {g : β → α} (z : Read Γ w) (e : Ext Γ Δ g) :
    Read Δ (fun y => w (g y)) := by
  intro γ Ξ r h; exact z (e.comp h)
theorem Read.ofKey (d : Domain Γ (fun x => Fin (m x)))
    (u : Fast Γ (fun x => Radix.key _ (w x))) : Read Γ w := by
  intro β Δ g e j k
  exact Fast.entry (v:=fun y => w (g y)) (i:=j) (e.fast u) k (e.fast d.length)
    (e.small d.bound) (.num 2)

theorem Read.window (r : Read Γ w) (d : Domain Γ (fun x => Fin (m x)))
    (u : Fast Γ a) (n : α → ℕ) : Read Γ (fun x => CNF.window (w x) (a x) (n x)) := by
  intro β Δ g e j k
  let l (y : β) := a (g y) + (j y).val
  let v (y : β) : Fin (m (g y)) := ⟨l y % m (g y),Nat.mod_lt _ (d.pos _)⟩
  have t := (e.fast u).add k
  have z := r e v (t.mod (e.fast d.length))
  apply ((t.lt (e.fast d.length)).select z (.num (Radix.key _ false))).congr
  intro y
  by_cases h : a (g y) + (j y).val < m (g y)
  · simp only [CNF.window,finSize,if_pos h,dif_pos h,v,l,Nat.mod_eq_of_lt h]
  · simp only [CNF.window,finSize,if_neg h,dif_neg h]

theorem Read.left {p : ∀ x, Bits (m x + n x)} (r : Read Γ p) :
    Read Γ (fun x j => p x (finSumFinEquiv (.inl (j : Fin (m x)))) ) := by
  intro β Δ g e j k
  apply r e
  simpa only [finSumFinEquiv_apply_left, Fin.coe_castAdd] using k

theorem Read.right {p : ∀ x, Bits (m x + n x)} (r : Read Γ p) (u : Fast Γ m) :
    Read Γ (fun x j => p x (finSumFinEquiv (.inr (j : Fin (n x))))) := by
  intro β Δ g e j k
  apply r e
  simpa only [finSumFinEquiv_apply_right] using (e.fast u).add k

theorem Read.array {p : ∀ x, Bits (m x * n x)} (r : Read Γ p) (u : Fast Γ n)
    (i : ∀ x, Fin (m x)) (h : Fast Γ (fun x => (i x).val)) :
    Read Γ (fun x j => p x (finProdFinEquiv (i x,(j : Fin (n x))))) := by
  intro β Δ g e j k
  apply r e
  exact k.add ((e.fast u).mul (e.fast h))

lemma readSum {n : ℕ} (x : Bits n) :
    readBits x = ∑ i : Fin n, 2^i.val * (if x i then 1 else 0) := by
  induction n with
  | zero => simp [readBits]
  | succ n ih =>
    rw [readBits,ih,Fin.sum_univ_succ,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc]
    rw [add_comm]

theorem Read.msb (r : Read Γ w) (d : Domain Γ (fun x => Fin (m x))) :
    Fast Γ (fun x => ((CNF.msb (m x)).get (w x)).val) := by
  change Fast Γ (fun x => readBits (w x ∘ Fin.rev) % 2^m x)
  apply Fast.mod _ ((Fast.num 2).power d.length d.bound)
  simp only [readSum]
  apply d.natSum
  intro β Δ g e j hj
  apply Fast.mul
  · exact (Fast.num 2).power hj ((e.small d.bound).mono fun y => (j y).isLt.le)
  have f := r e (fun y => (j y).rev)
    ((((e.fast d.length).sub (.num 1)).sub hj).congr (by intro y; change m (g y) - 1 - (j y).val = (j y).rev.val; simp [Fin.rev]; omega))
  have c := (f.eq (.num (Radix.key _ true))).iff
    (Q:=fun y => w (g y) (j y).rev = true) fun _ => (Radix.inj Bool).eq_iff
  apply (c.select (.num 1) (.num 0)).congr
  intro y; by_cases h : w (g y) (j y).rev = true <;> simp [h]

end
end PriceTime
