import UniformTickets
namespace PriceTime
open Astra Astra.Finite Finset Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

lemma rsize (X : Type) [a : Radix X] [Fintype X] : a.size = Fintype.card X :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr a.code).symm

lemma pairCode {A B : Type} [a : Radix A] [b : Radix B] (z : A × B) :
    Radix.key _ z = Radix.key _ z.2 + b.size * Radix.key _ z.1 := rfl

lemma splitPair {A B : Type} [a : Radix A] [b : Radix B] (z : A × B) :
    Radix.key _ z / b.size = Radix.key _ z.1 ∧ Radix.key _ z % b.size = Radix.key _ z.2 := by
  have h : Radix.key _ z.2 < b.size := (b.code z.2).isLt
  rw [pairCode, Nat.add_mul_div_left _ _ (by omega : 0 < b.size),
    Nat.div_eq_of_lt h, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

def factors (w : ℕ → ℕ) (n : ℕ) := ∏ j ∈ range n, w j
lemma succFactors (w : ℕ → ℕ) (n : ℕ) :
    factors w (n+1) = w n * factors w n := by unfold factors; rw [prod_range_succ,mul_comm]

lemma vecSize (w : ℕ → ℕ) (n : ℕ) (B : Fin n → Type) (a : ∀ i, Radix (B i))
    (h : ∀ i, (a i).size = w (n-(i.val+1))) : (Radix.vector n B a).size = factors w n := by
  induction n with
  | zero => simp [Radix.vector,factors]
  | succ n ih =>
    change (a 0).size * (Radix.vector n (fun i => B i.succ) (fun i => a i.succ)).size = _
    rw [succFactors,h,ih]
    · simp
    · intro i; rw [h]; simp

lemma subdigit {w : ℕ → ℕ} {n i : ℕ} (h : i < n) (x y : ℕ) :
    ((y + factors w n * x) / factors w i) % w i = (y / factors w i) % w i := by
  have div : factors w (i+1) ∣ factors w n := by
    unfold factors
    exact prod_dvd_prod_of_subset _ _ _ (range_mono h)
  obtain ⟨z,hz⟩ := div
  rw [hz,succFactors]
  by_cases hp : factors w i = 0
  · simp [hp]
  rw [mul_comm (w i),mul_assoc,mul_assoc,Nat.add_mul_div_left _ _ (by omega : 0 < factors w i),
    Nat.add_mul_mod_self_left]

lemma digit (w : ℕ → ℕ) (n : ℕ) (B : Fin n → Type) (a : ∀ i, Radix (B i))
    (h : ∀ i, (a i).size = w (n-(i.val+1))) (x : ∀ i, B i) (j : Fin n) :
    ((Radix.vector n B a).code x).val / factors w (n-(j.val+1)) % w (n-(j.val+1)) =
    ((a j).code (x j)).val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let C := fun i : Fin n => B i.succ
    let d := fun i : Fin n => a i.succ
    let y := fun i : Fin n => x i.succ
    have hc : ∀ i, (d i).size = w (n-(i.val+1)) := by intro i; unfold d; rw [h]; simp
    let t := Radix.vector n C d
    have ht : t.size = factors w n := vecSize w n C d hc
    have e : ((Radix.vector (n+1) B a).code x).val =
        (t.code y).val + factors w n * ((a 0).code (x 0)).val := by rw [←ht]; rfl
    rw [e]
    induction j using Fin.cases with
    | zero =>
      have hy : (t.code y).val < factors w n := ht ▸ (t.code y).isLt
      have ha := lt_of_lt_of_eq ((a 0).code (x 0)).isLt (h 0)
      simp only [Fin.val_zero,zero_add,Nat.add_sub_cancel] at ha ⊢
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < factors w n),Nat.div_eq_of_lt hy,zero_add,
        Nat.mod_eq_of_lt ha]
    | succ j =>
      simp only [Fin.val_succ,Nat.add_sub_add_right]
      rw [subdigit (by omega : n-(j.val+1)<n)]
      exact ih C d hc y j

#print axioms digit
end
end PriceTime
